#!/usr/bin/env python3
"""
Reproducible generator for the publication figures in figures/:
  1. figures/classification_map.png
  2. figures/affine_family_coverage.png

Zero external Python dependencies (Python 3 standard library only).
Builds clean vector SVGs and rasterizes them to PNG via headless Chrome
(or another available Chromium binary), with lossless zlib level-9 PNG
recompression to keep file sizes compact.
"""

from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import zlib

HERE = Path(__file__).resolve().parent

# Exact 13 affine families metadata: (D, res, r, a, b0, total_blocks, paths)
FAMILIES_META = [
    (12, 0, 24, 0, 9, 30, 6),
    (12, 1, 37, 1, 14, 43, 6),
    (12, 3, 27, 0, 10, 33, 6),
    (12, 4, 28, 1, 11, 34, 6),
    (12, 5, 29, 0, 11, 35, 6),
    (12, 7, 31, 0, 12, 37, 6),
    (12, 8, 32, 0, 12, 38, 6),
    (12, 9, 21, 1, 8, 27, 6),
    (12, 11, 23, 1, 9, 29, 6),
    (16, 2, 34, 0, 39, 42, 8),
    (16, 6, 38, 0, 43, 46, 8),
    (16, 10, 26, 0, 30, 34, 8),
    (16, 14, 30, 0, 34, 38, 8),
]

# Finite lifting certificate rim sizes (30 total)
FINITE_CERTS = {
    3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 38,
}
CLASSICAL_FOUR = {3, 4, 5, 8}

# Cited computational non-graceful ranges (Zhou et al. 2019, Prop. 5)
ZHOU_NON_GRACEFUL = {
    6: set(range(5, 36, 2)),
    10: set(range(7, 26, 2)),
    14: {7, 9},
}
SMALL_POSITIVE = {
    6: {1, 3},
    10: {1, 3, 5},
    14: {1, 3, 5},
}


def cell_status(p: int, q: int) -> str:
    """Return classification status code for G(p, q)."""
    if p % 4 == 2 and q % 2 == 0:
        return "parity"
    if p in (6, 10, 14):
        if q in SMALL_POSITIVE[p]:
            return "small_pos"
        if q in ZHOU_NON_GRACEFUL[p]:
            return "zhou_neg"
        return "open"
    if p % 4 == 2:
        return "paired_finite" if p in FINITE_CERTS else "paired_affine"
    return "single_finite" if p in FINITE_CERTS else "single_affine"


def build_classification_map_svg() -> tuple[str, int, int]:
    """Generate SVG for figures/classification_map.png."""
    W, H = 1320, 720
    p_list = list(range(3, 55))  # 52 columns: p = 3..54
    q_segments = [
        list(range(1, 12)),   # 1..11 (shows p=14 cutoff at q=11)
        [25, 26, 27],         # shows p=10 cutoff at q=27
        [35, 36, 37, 38],     # shows p=6 cutoff at q=37
    ]

    left_x = 102
    cell_w = 19
    cell_h = 21
    gap_y = 16
    top_grid_y = 118

    all_rows: list[tuple[int, float]] = []
    cur_y = top_grid_y
    break_ys: list[tuple[float, str]] = []
    seg_order = [
        (list(reversed(q_segments[2])), None),
        (list(reversed(q_segments[1])), "28..34"),
        (list(reversed(q_segments[0])), "12..24"),
    ]
    for qs, brk_label in seg_order:
        if brk_label is not None:
            break_ys.append((cur_y + gap_y / 2.0, brk_label))
            cur_y += gap_y
        for q in qs:
            all_rows.append((q, cur_y))
            cur_y += cell_h
    grid_bottom_y = cur_y

    COLORS = {
        "single_finite": "#2B7A9E",   # Steel blue (finite single-step)
        "single_affine": "#155E75",   # Deep cyan-blue (D=12 affine)
        "paired_finite": "#2A9D8F",   # Teal (finite paired-step)
        "paired_affine": "#166534",   # Deep forest green (D=16 affine)
        "small_pos":     "#6EE7B7",   # Soft mint (8 small witnesses)
        "parity":        "#DC4C46",   # Coral red (Rosa parity obstruction)
        "zhou_neg":      "#F59E0B",   # Amber (Zhou et al. Prop. 5)
        "open":          "#F3F4F6",   # Hatched light gray with '?' (Open)
    }

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        '<defs>',
        '  <pattern id="openHatch" width="6" height="6" patternTransform="rotate(45 0 0)" patternUnits="userSpaceOnUse">',
        '    <rect width="6" height="6" fill="#F8FAFC"/>',
        '    <line x1="0" y1="0" x2="0" y2="6" stroke="#94A3B8" stroke-width="1.3"/>',
        '  </pattern>',
        '</defs>',
        '<style>',
        '  text { font-family: -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif; fill: #0F172A; -webkit-font-smoothing: antialiased; }',
        '  .title { font-size: 20px; font-weight: 700; }',
        '  .subtitle { font-size: 12.5px; fill: #475569; }',
        '  .axis-title { font-size: 12.5px; font-weight: 600; fill: #1E293B; }',
        '  .tick { font-size: 10.5px; fill: #334155; }',
        '  .brk { font-size: 9.8px; fill: #64748B; font-style: italic; }',
        '  .small-lbl { font-size: 10.5px; font-weight: 600; }',
        '  .qmark { font-size: 11.5px; font-weight: 700; fill: #1E293B; }',
        '  .legend-txt { font-size: 11.2px; fill: #334155; }',
        '</style>',
        f'<rect width="{W}" height="{H}" fill="#FFFFFF"/>',
        '<text x="32" y="34" class="title">Gracefulness Classification Map of Generalized Cone Graphs G(p, q) = C_p + Kbar_q</text>',
        '<text x="32" y="54" class="subtitle">Lean 4.36.0 biconditional holds for all p &gt;= 18, q &gt;= 1 (and all p &gt;= 3, p != 2 mod 4); odd q remains open only at p in {6, 10, 14}</text>',
    ]

    x_p3 = left_x
    x_p18 = left_x + (18 - 3) * cell_w
    x_p39 = left_x + (39 - 3) * cell_w
    x_p55 = left_x + len(p_list) * cell_w
    cont_gap = 16
    cont_x = x_p55 + cont_gap
    cont_ps = [55, 56, 57, 58]  # represent p mod 4 = 3, 0, 1, 2 for p >= 55
    grid_right_x = cont_x + len(cont_ps) * cell_w

    # Top regime brackets
    by = 96
    lines.append(f'<line x1="{x_p3+2:.1f}" y1="{by}" x2="{x_p18-4:.1f}" y2="{by}" stroke="#64748B" stroke-width="1.5"/>')
    lines.append(f'<line x1="{x_p3+2:.1f}" y1="{by}" x2="{x_p3+2:.1f}" y2="{by+6}" stroke="#64748B" stroke-width="1.5"/>')
    lines.append(f'<line x1="{x_p18-4:.1f}" y1="{by}" x2="{x_p18-4:.1f}" y2="{by+6}" stroke="#64748B" stroke-width="1.5"/>')
    lines.append(f'<text x="{(x_p3 + x_p18)/2:.1f}" y="{by-7}" text-anchor="middle" class="small-lbl" fill="#475569">Small regime (p &lt;= 17)</text>')

    lines.append(f'<line x1="{x_p18+4:.1f}" y1="{by}" x2="{x_p39-4:.1f}" y2="{by}" stroke="#0F766E" stroke-width="1.8"/>')
    lines.append(f'<line x1="{x_p18+4:.1f}" y1="{by}" x2="{x_p18+4:.1f}" y2="{by+6}" stroke="#0F766E" stroke-width="1.8"/>')
    lines.append(f'<line x1="{x_p39-4:.1f}" y1="{by}" x2="{x_p39-4:.1f}" y2="{by+6}" stroke="#0F766E" stroke-width="1.8"/>')
    lines.append(f'<text x="{(x_p18 + x_p39)/2:.1f}" y="{by-7}" text-anchor="middle" class="small-lbl" fill="#0F766E">Finite certs + families (p = 33, 35, 36)</text>')

    lines.append(f'<line x1="{x_p39+4:.1f}" y1="{by}" x2="{grid_right_x-2:.1f}" y2="{by}" stroke="#155E75" stroke-width="1.8"/>')
    lines.append(f'<line x1="{x_p39+4:.1f}" y1="{by}" x2="{x_p39+4:.1f}" y2="{by+6}" stroke="#155E75" stroke-width="1.8"/>')
    lines.append(f'<line x1="{grid_right_x-2:.1f}" y1="{by}" x2="{grid_right_x-2:.1f}" y2="{by+6}" stroke="#155E75" stroke-width="1.8"/>')
    lines.append(f'<text x="{(x_p39 + grid_right_x)/2:.1f}" y="{by-7}" text-anchor="middle" class="small-lbl" fill="#155E75">13 Closed-Form Affine Families (all p &gt;= 39)</text>')

    # Draw main grid cells
    for q, y in all_rows:
        lines.append(f'<text x="{left_x - 10}" y="{y + cell_h/2 + 3.8:.1f}" text-anchor="end" class="tick">{q}</text>')
        for i, p in enumerate(p_list):
            x = left_x + i * cell_w
            st = cell_status(p, q)
            fill = "url(#openHatch)" if st == "open" else COLORS[st]
            stroke = "#475569" if st == "open" else "#FFFFFF"
            lines.append(
                f'<rect x="{x + 0.8:.1f}" y="{y + 0.8:.1f}" width="{cell_w - 1.6:.1f}" height="{cell_h - 1.6:.1f}" '
                f'rx="2.3" fill="{fill}" stroke="{stroke}" stroke-width="0.95"/>'
            )
            if st == "open":
                lines.append(f'<text x="{x + cell_w/2:.1f}" y="{y + cell_h/2 + 4.0:.1f}" text-anchor="middle" class="qmark">?</text>')

        for j, p_rep in enumerate(cont_ps):
            x = cont_x + j * cell_w
            st = cell_status(p_rep, q)
            lines.append(
                f'<rect x="{x + 0.8:.1f}" y="{y + 0.8:.1f}" width="{cell_w - 1.6:.1f}" height="{cell_h - 1.6:.1f}" '
                f'rx="2.3" fill="{COLORS[st]}" stroke="#FFFFFF" stroke-width="0.95" opacity="0.9"/>'
            )

    # Highlight q = 2 row (Redl's double-cone question) with clean right callout
    y_q2 = dict(all_rows)[2]
    lines.append(
        f'<rect x="{left_x - 1:.1f}" y="{y_q2 - 0.5:.1f}" width="{grid_right_x - left_x + 2:.1f}" '
        f'height="{cell_h + 1:.1f}" fill="none" stroke="#0F172A" stroke-width="1.25" stroke-dasharray="4,3" rx="3"/>'
    )
    callout_x = grid_right_x + 12
    lines.append(f'<line x1="{grid_right_x + 2:.1f}" y1="{y_q2 + cell_h/2:.1f}" x2="{callout_x - 3:.1f}" y2="{y_q2 + cell_h/2:.1f}" stroke="#0F172A" stroke-width="1.2"/>')
    lines.append(f'<text x="{callout_x:.1f}" y="{y_q2 + cell_h/2 - 1:.1f}" class="small-lbl" fill="#0F172A">q = 2: Redl</text>')
    lines.append(f'<text x="{callout_x:.1f}" y="{y_q2 + cell_h/2 + 12:.1f}" class="tick" fill="#475569">double cones</text>')
    lines.append(f'<text x="{callout_x:.1f}" y="{y_q2 + cell_h/2 + 24:.1f}" class="tick" fill="#475569">resolved</text>')

    # Right-side open-ray annotations next to q = 37, q = 27, q = 11
    y_q37 = dict(all_rows)[37]
    y_q27 = dict(all_rows)[27]
    y_q11 = dict(all_rows)[11]
    lines.append(f'<text x="{callout_x:.1f}" y="{y_q37 + cell_h/2 + 3.5:.1f}" class="tick" fill="#475569">p=6 open (&gt;=37)</text>')
    lines.append(f'<text x="{callout_x:.1f}" y="{y_q27 + cell_h/2 + 3.5:.1f}" class="tick" fill="#475569">p=10 open (&gt;=27)</text>')
    lines.append(f'<text x="{callout_x:.1f}" y="{y_q11 + cell_h/2 + 3.5:.1f}" class="tick" fill="#475569">p=14 open (&gt;=11)</text>')

    # Horizontal break indicators (placed cleanly between y-axis title and grid)
    for by_mid, label in break_ys:
        lines.append(f'<line x1="{left_x}" y1="{by_mid:.1f}" x2="{grid_right_x:.1f}" y2="{by_mid:.1f}" stroke="#94A3B8" stroke-width="1.1" stroke-dasharray="5,4"/>')
        lines.append(f'<text x="{left_x - 10}" y="{by_mid + 3.5:.1f}" text-anchor="end" class="brk">{label}</text>')

    # Vertical break indicator between p=54 and continuation
    mid_vx = x_p55 + cont_gap / 2.0
    lines.append(f'<line x1="{mid_vx:.1f}" y1="{top_grid_y}" x2="{mid_vx:.1f}" y2="{grid_bottom_y:.1f}" stroke="#94A3B8" stroke-width="1.2" stroke-dasharray="4,4"/>')
    lines.append(f'<text x="{mid_vx:.1f}" y="{grid_bottom_y + 17:.1f}" text-anchor="middle" class="tick" fill="#64748B">...</text>')

    # Vertical threshold lines at p = 18 and p = 39
    lines.append(f'<line x1="{x_p18:.1f}" y1="{top_grid_y - 6}" x2="{x_p18:.1f}" y2="{grid_bottom_y + 5:.1f}" stroke="#0F172A" stroke-width="2.2" stroke-dasharray="6,3"/>')
    lines.append(f'<line x1="{x_p39:.1f}" y1="{top_grid_y - 4}" x2="{x_p39:.1f}" y2="{grid_bottom_y + 3:.1f}" stroke="#475569" stroke-width="1.3" stroke-dasharray="3,3"/>')

    # X-axis ticks
    xtick_y = grid_bottom_y + 17
    for i, p in enumerate(p_list):
        if p in (3, 6, 10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54):
            cx = left_x + i * cell_w + cell_w / 2.0
            weight = ' font-weight="700"' if p in (6, 10, 14, 18) else ""
            lines.append(f'<text x="{cx:.1f}" y="{xtick_y:.1f}" text-anchor="middle" class="tick"{weight}>{p}</text>')
    for j, ml in enumerate(["3", "0", "1", "2"]):
        cx = cont_x + j * cell_w + cell_w / 2.0
        lines.append(f'<text x="{cx:.1f}" y="{xtick_y:.1f}" text-anchor="middle" class="tick">{ml}</text>')
    lines.append(f'<text x="{cont_x + 2 * cell_w:.1f}" y="{xtick_y + 14:.1f}" text-anchor="middle" class="tick" fill="#475569">p &gt;= 55 (mod 4)</text>')

    # Axis titles (well separated from tick labels)
    lines.append(f'<text x="{(left_x + x_p55)/2:.1f}" y="{xtick_y + 22:.1f}" text-anchor="middle" class="axis-title">Rim cycle length p (number of vertices in C_p)</text>')
    mid_y = (top_grid_y + grid_bottom_y) / 2.0
    lines.append(f'<text x="22" y="{mid_y:.1f}" text-anchor="middle" transform="rotate(-90 22 {mid_y:.1f})" class="axis-title">Apex count q (isolated vertices in Kbar_q)</text>')

    # Legend box at bottom
    leg_y = grid_bottom_y + 50
    lines.append(f'<rect x="32" y="{leg_y:.1f}" width="{W - 64}" height="104" rx="8" fill="#F8FAFC" stroke="#CBD5E1" stroke-width="1.2"/>')

    leg_items = [
        (0, 0, COLORS["single_finite"], "#FFFFFF", "Graceful: finite single-step cert (p != 2 mod 4, all q >= 1)"),
        (0, 1, COLORS["single_affine"], "#FFFFFF", "Graceful: 9 affine families D = 12 (p != 2 mod 4, all q >= 1)"),
        (0, 2, COLORS["small_pos"],     "#FFFFFF", "Graceful: 8 direct small witnesses (p in {6, 10, 14}, Prop. 5)"),
        (1, 0, COLORS["paired_finite"], "#FFFFFF", "Graceful: finite paired-step cert (p = 2 mod 4 >= 18, odd q)"),
        (1, 1, COLORS["paired_affine"], "#FFFFFF", "Graceful: 4 affine families D = 16 (p = 2 mod 4 >= 42, odd q)"),
        (1, 2, COLORS["parity"],        "#FFFFFF", "Non-graceful: Rosa parity obstruction (p = 2 mod 4, even q, Thm. 1)"),
        (2, 0, COLORS["zhou_neg"],      "#FFFFFF", "Non-graceful: Zhou et al. (2019) Prop. 5 (cited, not in Lean)"),
        (2, 1, "url(#openHatch)",       "#475569", "OPEN odd q: p = 6 (q >= 37), p = 10 (q >= 27), p = 14 (q >= 11)"),
    ]
    col_xs = [48, 460, 878]
    for col, row, fill, border, label in leg_items:
        lx = col_xs[col]
        ly = leg_y + 17 + row * 28
        lines.append(f'<rect x="{lx}" y="{ly:.1f}" width="17" height="15" rx="3" fill="{fill}" stroke="{border}" stroke-width="1.05"/>')
        if "OPEN" in label:
            lines.append(f'<text x="{lx + 8.5}" y="{ly + 11.6:.1f}" text-anchor="middle" class="qmark">?</text>')
        lines.append(f'<text x="{lx + 24}" y="{ly + 11.6:.1f}" class="legend-txt">{label}</text>')

    lines.append(f'<text x="{col_xs[2]}" y="{leg_y + 17 + 2 * 28 + 11.6:.1f}" class="legend-txt" fill="#475569">Dashed line at p = 18: Theorem 4 threshold (sharp via G(14,7)).</text>')

    lines.append("</svg>")
    return "\n".join(lines), W, H


def build_coverage_svg() -> tuple[str, int, int]:
    """Generate SVG for figures/affine_family_coverage.png."""
    W, H = 1200, 646

    track_left = 190
    track_right = 910
    max_p = 80.0
    p_to_x = lambda p: track_left + (p / max_p) * (track_right - track_left)

    top_y = 94
    row_h = 30.0
    group_gap = 26.0

    single_rows = [m for m in FAMILIES_META if m[0] == 12]
    paired_rows = [m for m in FAMILIES_META if m[0] == 16]

    y_single_hdr = top_y + 12
    y_single_start = y_single_hdr + 14
    y_paired_hdr = y_single_start + len(single_rows) * row_h + group_gap - 6
    y_paired_start = y_paired_hdr + 14
    bottom_axis_y = y_paired_start + len(paired_rows) * row_h + 6

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        '<defs>',
        '  <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6.2" markerHeight="6.2" orient="auto">',
        '    <path d="M 0 1 L 8 5 L 0 9 z" fill="#155E75"/>',
        '  </marker>',
        '  <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6.2" markerHeight="6.2" orient="auto">',
        '    <path d="M 0 1 L 8 5 L 0 9 z" fill="#166534"/>',
        '  </marker>',
        '</defs>',
        '<style>',
        '  text { font-family: -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif; fill: #0F172A; -webkit-font-smoothing: antialiased; }',
        '  .title { font-size: 20px; font-weight: 700; }',
        '  .subtitle { font-size: 12.5px; fill: #475569; }',
        '  .grp-hdr { font-size: 12px; font-weight: 700; }',
        '  .row-lbl { font-size: 11.5px; font-weight: 600; fill: #1E293B; }',
        '  .row-sub { font-size: 10px; fill: #64748B; }',
        '  .node-lbl { font-size: 9.5px; font-weight: 700; fill: #FFFFFF; }',
        '  .node-lbl-dark { font-size: 9.5px; font-weight: 700; fill: #1E293B; }',
        '  .tick { font-size: 10.5px; fill: #475569; }',
        '  .bar-txt { font-size: 10.5px; fill: #334155; }',
        '  .hdr-col { font-size: 11.5px; font-weight: 700; fill: #334155; }',
        '</style>',
        f'<rect width="{W}" height="{H}" fill="#FFFFFF"/>',
        '<text x="32" y="34" class="title">Closed-Form Proof Architecture: 13 Affine Families (466 Blocks) and 30 Finite Certificates</text>',
        '<text x="32" y="54" class="subtitle">Every admissible rim size p &gt;= 3 (p not in {6, 10, 14}) falls into one of 9 single-step (D = 12) or 4 paired-step (D = 16) residue tracks</text>',
    ]

    # Column headers
    bar_x = 956
    bar_max_w = 150
    lines.append(f'<text x="32" y="80" class="hdr-col">Residue Track (p = Dn + r)</text>')
    lines.append(f'<text x="{(track_left + track_right)/2:.1f}" y="80" text-anchor="middle" class="hdr-col">Rim Size p Coverage (Finite Certificates -&gt; Infinite Affine Ray for n &gt;= 1)</text>')
    lines.append(f'<text x="{bar_x}" y="80" class="hdr-col">Blocks (Sing. + Paths = Total)</text>')

    # Background vertical gridlines only across track zones (not behind group headers!)
    grid_top1 = y_single_start - 4
    grid_bot1 = y_single_start + len(single_rows) * row_h + 2
    grid_top2 = y_paired_start - 4
    grid_bot2 = bottom_axis_y

    for p_tick in range(0, 81, 10):
        gx = p_to_x(p_tick)
        lines.append(f'<line x1="{gx:.1f}" y1="{grid_top1:.1f}" x2="{gx:.1f}" y2="{grid_bot1:.1f}" stroke="#E2E8F0" stroke-width="1"/>')
        lines.append(f'<line x1="{gx:.1f}" y1="{grid_top2:.1f}" x2="{gx:.1f}" y2="{grid_bot2:.1f}" stroke="#E2E8F0" stroke-width="1"/>')
        lines.append(f'<text x="{gx:.1f}" y="{bottom_axis_y + 16:.1f}" text-anchor="middle" class="tick">{p_tick}</text>')

    # Cutoff vertical reference lines at p = 18 and p = 39
    x18 = p_to_x(18)
    x39 = p_to_x(39)
    for x_ref, col, dash, sw in ((x18, "#0F172A", "5,3", "1.6"), (x39, "#475569", "3,3", "1.4")):
        lines.append(f'<line x1="{x_ref:.1f}" y1="{grid_top1:.1f}" x2="{x_ref:.1f}" y2="{grid_bot1:.1f}" stroke="{col}" stroke-width="{sw}" stroke-dasharray="{dash}"/>')
        lines.append(f'<line x1="{x_ref:.1f}" y1="{grid_top2:.1f}" x2="{x_ref:.1f}" y2="{grid_bot2:.1f}" stroke="{col}" stroke-width="{sw}" stroke-dasharray="{dash}"/>')

    lines.append(f'<text x="{x18:.1f}" y="{bottom_axis_y + 32:.1f}" text-anchor="middle" class="row-lbl" fill="#0F172A">p = 18 (Thm. 4)</text>')
    lines.append(f'<text x="{x39:.1f}" y="{bottom_axis_y + 32:.1f}" text-anchor="middle" class="row-lbl" fill="#475569">p = 39 (all n &gt;= 1)</text>')

    # Group headers (completely unobstructed)
    lines.append(f'<text x="32" y="{y_single_hdr:.1f}" class="grp-hdr" fill="#155E75">Single-Step Families (D = 12, p != 2 mod 4, all q &gt;= 1; 24 finite certs + 9 families)</text>')
    lines.append(f'<text x="32" y="{y_paired_hdr:.1f}" class="grp-hdr" fill="#166534">Paired-Step Families (D = 16, p = 2 mod 4, odd q &gt;= 1; 6 finite certs + 4 families)</text>')

    def draw_track(meta, cy: float):
        D, res, r, a, b0, total_blk, paths = meta
        singletons = total_blk - paths
        p1 = D + r
        is_paired = (D == 16)
        ray_col = "#166534" if is_paired else "#155E75"
        cert_col = "#2A9D8F" if is_paired else "#2B7A9E"
        arrow_id = "arrowGreen" if is_paired else "arrowBlue"

        lines.append(f'<rect x="30" y="{cy - row_h/2 + 2:.1f}" width="{W - 60}" height="{row_h - 4:.1f}" rx="4" fill="#F8FAFC"/>')

        lines.append(f'<text x="36" y="{cy - 0.5:.1f}" class="row-lbl">p = {D}n + {r} (mod {D}: {res})</text>')
        param_str = f"a={a}, b=18n+{b0}" if is_paired else f"a={a}, b=4n+{b0}"
        lines.append(f'<text x="36" y="{cy + 10.5:.1f}" class="row-sub">{param_str}</text>')

        lines.append(f'<line x1="{track_left}" y1="{cy:.1f}" x2="{track_right}" y2="{cy:.1f}" stroke="#CBD5E1" stroke-width="1"/>')

        if is_paired and res in (6, 10, 14):
            xs = p_to_x(res)
            lines.append(f'<rect x="{xs - 10.5:.1f}" y="{cy - 9:.1f}" width="21" height="18" rx="4" fill="#FEF3C7" stroke="#D97706" stroke-width="1.35"/>')
            lines.append(f'<text x="{xs:.1f}" y="{cy + 3.4:.1f}" text-anchor="middle" class="node-lbl-dark">{res}</text>')

        p_cur = res if res >= 3 else res + D
        while p_cur < p1:
            if p_cur in FINITE_CERTS:
                cx = p_to_x(p_cur)
                if p_cur in CLASSICAL_FOUR:
                    lines.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="9.8" fill="#FFFFFF" stroke="{cert_col}" stroke-width="2.1"/>')
                    lines.append(f'<text x="{cx:.1f}" y="{cy + 3.3:.1f}" text-anchor="middle" class="node-lbl-dark">{p_cur}</text>')
                else:
                    lines.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="9.8" fill="{cert_col}"/>')
                    lines.append(f'<text x="{cx:.1f}" y="{cy + 3.3:.1f}" text-anchor="middle" class="node-lbl">{p_cur}</text>')
            p_cur += D

        x_start = p_to_x(p1)
        lines.append(
            f'<line x1="{x_start:.1f}" y1="{cy:.1f}" x2="{track_right + 12:.1f}" y2="{cy:.1f}" '
            f'stroke="{ray_col}" stroke-width="3.8" marker-end="url(#{arrow_id})"/>'
        )
        for n_idx in (1, 2):
            pn = D * n_idx + r
            if pn <= max_p - 2:
                cx = p_to_x(pn)
                lines.append(f'<rect x="{cx - 12:.1f}" y="{cy - 8.8:.1f}" width="24" height="17.6" rx="8.8" fill="{ray_col}"/>')
                lines.append(f'<text x="{cx:.1f}" y="{cy + 3.3:.1f}" text-anchor="middle" class="node-lbl">{pn}</text>')

        scale = bar_max_w / 50.0
        w_sing = singletons * scale
        w_path = paths * scale
        bar_y = cy - 7.0
        lines.append(f'<rect x="{bar_x}" y="{bar_y:.1f}" width="{w_sing:.1f}" height="14" rx="2" fill="{cert_col}" opacity="0.82"/>')
        lines.append(f'<rect x="{bar_x + w_sing:.1f}" y="{bar_y:.1f}" width="{w_path:.1f}" height="14" rx="2" fill="{ray_col}"/>')
        lines.append(f'<text x="{bar_x + w_sing + w_path + 8:.1f}" y="{cy + 3.6:.1f}" class="bar-txt">{singletons} + {paths} = {total_blk}</text>')

    for idx, meta in enumerate(single_rows):
        draw_track(meta, y_single_start + idx * row_h + row_h / 2.0)
    for idx, meta in enumerate(paired_rows):
        draw_track(meta, y_paired_start + idx * row_h + row_h / 2.0)

    # Bottom legend box (fits comfortably inside H = 646)
    leg_y = bottom_axis_y + 42
    lines.append(f'<rect x="30" y="{leg_y:.1f}" width="{W - 60}" height="40" rx="7" fill="#F8FAFC" stroke="#CBD5E1" stroke-width="1.2"/>')
    cy_l = leg_y + 20
    lines.append(f'<circle cx="52" cy="{cy_l:.1f}" r="7.5" fill="#2B7A9E"/>')
    lines.append(f'<text x="66" y="{cy_l + 3.6:.1f}" class="bar-txt">26 certs from Lyle (2026)</text>')
    lines.append(f'<circle cx="240" cy="{cy_l:.1f}" r="7.5" fill="#FFFFFF" stroke="#2B7A9E" stroke-width="2.0"/>')
    lines.append(f'<text x="254" y="{cy_l + 3.6:.1f}" class="bar-txt">4 classical certs (3, 4, 5, 8)</text>')
    lines.append(f'<rect x="444" y="{cy_l - 7.5:.1f}" width="16" height="15" rx="3" fill="#FEF3C7" stroke="#D97706" stroke-width="1.35"/>')
    lines.append(f'<text x="467" y="{cy_l + 3.6:.1f}" class="bar-txt">Small boundary p in {{6, 10, 14}}</text>')
    lines.append(f'<rect x="656" y="{cy_l - 6.5:.1f}" width="22" height="13" rx="6.5" fill="#155E75"/>')
    lines.append(f'<text x="685" y="{cy_l + 3.6:.1f}" class="bar-txt">Affine ray n &gt;= 1 (13 families: 378 singletons + 88 paths = 466 blocks)</text>')

    lines.append("</svg>")
    return "\n".join(lines), W, H


def recompress_png_lossless(path: Path) -> None:
    """Losslessly optimize PNG: drop opaque alpha channel (RGBA->RGB) and compress with zlib level 9."""
    data = path.read_bytes()
    assert data[:8] == b"\x89PNG\r\n\x1a\n", "Not a valid PNG"
    pos = 8
    ihdr = None
    idat_parts: list[bytes] = []
    other_chunks: list[tuple[bytes, bytes]] = []
    while pos < len(data):
        length = struct.unpack(">I", data[pos : pos + 4])[0]
        ctype = data[pos + 4 : pos + 8]
        cdata = data[pos + 8 : pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR":
            ihdr = cdata
        elif ctype == b"IDAT":
            idat_parts.append(cdata)
        elif ctype not in (b"IEND",):
            other_chunks.append((ctype, cdata))

    assert ihdr is not None
    width, height, bit_depth, color_type, comp, filt, interlace = struct.unpack(">IIBBBBB", ihdr)
    raw = zlib.decompress(b"".join(idat_parts))

    # If 8-bit RGBA (color_type=6) and non-interlaced, decode scanlines and convert to RGB if fully opaque
    if bit_depth == 8 and color_type == 6 and interlace == 0:
        stride = width * 4
        prev = bytearray(stride)
        rgb_rows = bytearray()
        all_opaque = True
        idx = 0
        for _ in range(height):
            ftype = raw[idx]
            idx += 1
            row = bytearray(raw[idx : idx + stride])
            idx += stride
            if ftype == 1:  # Sub
                for i in range(4, stride):
                    row[i] = (row[i] + row[i - 4]) & 0xFF
            elif ftype == 2:  # Up
                for i in range(stride):
                    row[i] = (row[i] + prev[i]) & 0xFF
            elif ftype == 3:  # Average
                for i in range(stride):
                    left = row[i - 4] if i >= 4 else 0
                    row[i] = (row[i] + ((left + prev[i]) >> 1)) & 0xFF
            elif ftype == 4:  # Paeth
                for i in range(stride):
                    a = row[i - 4] if i >= 4 else 0
                    b = prev[i]
                    c = prev[i - 4] if i >= 4 else 0
                    p = a + b - c
                    pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                    pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                    row[i] = (row[i] + pr) & 0xFF
            prev = row
            if all_opaque:
                if any(row[i] != 255 for i in range(3, stride, 4)):
                    all_opaque = False
                    break
                # Apply PNG Up filter (2) or None (0) -> Sub (1) on RGB for crisp flat graphics
                rgb_rows.append(0)
                for i in range(0, stride, 4):
                    rgb_rows.extend(row[i : i + 3])
        if all_opaque:
            # Try filters None (0), Sub (1), Up (2) on RGB and pick smallest compressed size
            rgb_stride = width * 3
            sub_rows = bytearray()
            up_rows = bytearray()
            prev_rgb = bytes(rgb_stride)
            for r_idx in range(height):
                start = r_idx * (rgb_stride + 1) + 1
                cur_rgb = rgb_rows[start : start + rgb_stride]
                sub_rows.append(1)
                sub_rows.extend(cur_rgb[:3])
                sub_rows.extend((cur_rgb[k] - cur_rgb[k - 3]) & 0xFF for k in range(3, rgb_stride))
                up_rows.append(2)
                up_rows.extend((cur_rgb[k] - prev_rgb[k]) & 0xFF for k in range(rgb_stride))
                prev_rgb = cur_rgb
            candidates = [
                zlib.compress(bytes(rgb_rows), level=9),
                zlib.compress(bytes(sub_rows), level=9),
                zlib.compress(bytes(up_rows), level=9),
            ]
            best_idat = min(candidates, key=len)
            new_ihdr = struct.pack(">IIBBBBB", width, height, 8, 2, comp, filt, interlace)
            chunks = [(b"IHDR", new_ihdr)] + other_chunks + [(b"IDAT", best_idat), (b"IEND", b"")]
        else:
            chunks = [(b"IHDR", ihdr)] + other_chunks + [(b"IDAT", zlib.compress(raw, level=9)), (b"IEND", b"")]
    else:
        chunks = [(b"IHDR", ihdr)] + other_chunks + [(b"IDAT", zlib.compress(raw, level=9)), (b"IEND", b"")]

    buf = bytearray(b"\x89PNG\r\n\x1a\n")
    for ctype, cdata in chunks:
        buf.extend(struct.pack(">I", len(cdata)))
        buf.extend(ctype)
        buf.extend(cdata)
        buf.extend(struct.pack(">I", zlib.crc32(ctype + cdata) & 0xFFFFFFFF))
    if len(buf) < len(data):
        path.write_bytes(bytes(buf))


def find_chrome() -> str | None:
    for cand in (
        "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
        shutil.which("google-chrome"),
        shutil.which("chromium"),
        shutil.which("chromium-browser"),
    ):
        if cand and Path(cand).exists():
            return cand
    return None


def render_svg_to_png(svg_text: str, width: int, height: int, out_png: Path) -> None:
    chrome = find_chrome()
    if chrome is None:
        raise RuntimeError("No headless Chrome / Chromium found to rasterize SVG.")
    html = (
        "<!doctype html><html><head><meta charset='utf-8'>"
        "<style>html,body{margin:0;padding:0;overflow:hidden;background:#fff;}</style>"
        f"</head><body>{svg_text}</body></html>"
    )
    with tempfile.TemporaryDirectory() as td:
        html_path = Path(td) / "fig.html"
        html_path.write_text(html, encoding="utf-8")
        cmd = [
            chrome,
            "--headless=new",
            "--disable-gpu",
            "--hide-scrollbars",
            "--force-device-scale-factor=1",
            f"--window-size={width},{height}",
            f"--screenshot={out_png}",
            html_path.as_uri(),
        ]
        subprocess.run(cmd, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    recompress_png_lossless(out_png)


def main() -> int:
    figs = [
        ("classification_map.png", build_classification_map_svg),
        ("affine_family_coverage.png", build_coverage_svg),
    ]
    for name, builder in figs:
        svg, w, h = builder()
        assert "\u2014" not in svg and "\u2013" not in svg, f"Forbidden dash in {name}"
        out = HERE / name
        render_svg_to_png(svg, w, h, out)
        sz = out.stat().st_size
        print(f"Generated {out.name}: {w}x{h} px, {sz:,} bytes ({sz / 1024:.1f} KB)")
        assert sz <= 150 * 1024, f"{out.name} exceeds 150 KB cap ({sz} bytes)"
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
