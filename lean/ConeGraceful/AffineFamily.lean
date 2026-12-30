module

public import ConeGraceful.Checker

@[expose] public section

namespace ConeGraceful.Affine
open Family

variable {u : Family} {n : Nat}

def code (p : Nat) (x : Pt) : Int :=
  if x.1 then x.2 - (2*p+1 : Int) else x.2

def single (u : Family) (n : Nat) : SingleTemplate (u.size n) :=
  ⟨u.a,(ev n u.b).toNat,fun i => code (u.size n) (atIdx u n i)⟩
def paired (u : Family) (n : Nat) : PairedTemplate (u.size n) :=
  ⟨(ev n u.b).toNat,(ev n u.c).toNat,(single u n).tok⟩

theorem single_params (h : Checked u) (hs : u.pair = false) (hn : n ≥ 1) :
    u.size n ≥ 3 ∧ u.a < u.size n ∧ 0 ≤ ev n u.b ∧ ev n u.b < u.size n := by
  have ht := h.pre
  simp only [pre,hs,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨_,hp⟩,ha⟩,hb⟩,hb'⟩ := ht
  have h1 := leAll_sound hp n hn
  have h2 := lt_sound ha hn
  have h3 := leAll_sound hb n hn
  have h4 := lt_sound hb' hn
  simp only [ev_const,ev_p] at *
  omega

theorem paired_params (h : Checked u) (hs : u.pair = true) (hn : n ≥ 1) :
    u.size n ≥ 6 ∧ u.size n % 4 = 2 ∧ u.a = 0 ∧
    0 < ev n u.b ∧ ev n u.b < ev n u.c ∧ ev n u.c < 2 * (u.size n : Int) := by
  have ht := h.pre
  simp only [pre,hs,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨hd,hr,_,ha⟩,hp⟩,hb⟩,hbc⟩,hc⟩ := ht
  have h1 := leAll_sound hp n hn
  have h2 := lt_sound hb hn
  have h3 := lt_sound hbc hn
  have h4 := lt_sound hc hn
  simp only [ev_const,ev_p,ev_m,size,hd] at *
  omega

theorem safe_vertex (h : Checked u) (hn : n ≥ 1) (i : Fin (u.size n)) :
    ev n (u.floorBase (atIdx u n i).1) ≤ (atIdx u n i).2 ∧
    (atIdx u n i).2 ≤ ev n (u.ceilingBase (atIdx u n i).1) := by
  have hz := count_bad h hn (Nat.zero_lt_of_lt i.isLt)
  unfold observations at hz
  have hi := (countFin_eq_zero_iff _).mp (Nat.eq_zero_of_add_eq_zero_left hz) i
  simpa [Test.vert,bad,Kind.safe] using hi

theorem safe_edge (h : Checked u) (hn : n ≥ 1) (i : Fin (u.size n)) :
    let x := atIdx u n i
    let y := atIdx u n (SingleTemplate.nextIdx i)
    (x.1 = false ∧ y.1 = true → 0 < y.2 - x.2) ∧
    (x.1 = true ∧ y.1 = false → y.2 - x.2 < 0) := by
  have hz := count_bad h hn (Nat.zero_lt_of_lt i.isLt)
  unfold observations at hz
  have hi := (countFin_eq_zero_iff _).mp (Nat.eq_zero_of_add_eq_zero_right hz) i
  simpa [Test.edge,bad,Kind.safe] using hi

theorem basic_bounds (h : Checked u) (hn : n ≥ 1) (i : Fin (u.size n)) :
    0 ≤ (atIdx u n i).2 ∧ (atIdx u n i).2 ≤ 2 * (u.size n : Int) := by
  have hb := safe_vertex h hn i
  cases hs : u.pair with
  | false =>
    cases he : (atIdx u n i).1 <;> simp [floorBase,ceilingBase,hs,he] at hb <;> omega
  | true =>
    obtain ⟨_,_,_,_,hbc,hc⟩ := paired_params h hs hn
    cases he : (atIdx u n i).1 <;> simp [floorBase,ceilingBase,hs,he] at hb <;> omega

theorem decode_high (h : Checked u) (hn : n ≥ 1) (i : Fin (u.size n)) :
    (single u n).isHigh i = (atIdx u n i).1 := by
  have hb := basic_bounds h hn i
  cases he : (atIdx u n i).1 <;> simp [SingleTemplate.isHigh,single,code,he] <;> omega

theorem decode_base (h : Checked u) (hn : n ≥ 1) (i : Fin (u.size n)) :
    ((single u n).base i : Int) = (atIdx u n i).2 := by
  have hb := basic_bounds h hn i
  cases he : (atIdx u n i).1 <;> simp [SingleTemplate.base,single,code,he] <;>
    split <;> omega

theorem mag_nat (a b : Nat) : mag ((a : Int) - b) = natAbsDiff a b := by
  unfold mag natAbsDiff
  split <;> split <;> omega

theorem count_fixed (h : Checked u) (hn : n ≥ 1) (hp : 0 < u.size n) (d : Nat) :
    tally n d u.F = (single u n).cntF d := by
  unfold F
  rw [← count_wheel h hn hp]
  unfold observations SingleTemplate.cntF
  congr 1
  · apply countFin_congr
    intro i
    simp [Test.edge,wheel,Kind.mobile,Kind.axis,SingleTemplate.isMovingRim,
      ← decode_high h hn,← decode_base h hn,mag_nat,natAbsDiff_symm]
    congr 1
    apply decide_eq_decide
    omega
  · apply countFin_congr
    intro i
    change _ = (!(single u n).isHigh i && decide (natAbsDiff ((single u n).base i) u.a = d))
    simp [Test.vert,wheel,Kind.mobile,Kind.axis,← decode_high h hn,← decode_base h hn,mag_nat]
    congr 1
    apply decide_eq_decide
    omega

theorem count_moving (h : Checked u) (hn : n ≥ 1) (hp : 0 < u.size n) (d : Nat) :
    tally n d u.R = (single u n).cntM d := by
  unfold R
  rw [← count_wheel h hn hp]
  unfold observations SingleTemplate.cntM
  congr 1
  · apply countFin_congr
    intro i
    simp [Test.edge,wheel,Kind.mobile,Kind.axis,SingleTemplate.isMovingRim,
      ← decode_high h hn,← decode_base h hn,mag_nat,natAbsDiff_symm]
    congr 1
    apply decide_eq_decide
    omega
  · apply countFin_congr
    intro i
    change _ = ((single u n).isHigh i && decide (natAbsDiff ((single u n).base i) u.a = d))
    simp [Test.vert,wheel,Kind.mobile,Kind.axis,← decode_high h hn,← decode_base h hn,mag_nat]
    congr 1
    apply decide_eq_decide
    omega

theorem wheel_eq (h : Checked u) (hn : n ≥ 1) (hp : 0 < u.size n) (d : Nat) :
    (single u n).cntF d + (single u n).cntM d =
    if 1 ≤ d ∧ d ≤ 2 * u.size n then 1 else 0 := by
  rw [← count_fixed h hn hp,← count_moving h hn hp,← tally_append,equalBands_sound h.wheel hn]
  simp [tally,List.countP_cons]
  split <;> split <;> omega

theorem negative_weight (h : Checked u) (hn : n ≥ 1) (hp : 0 < u.size n)
    (moving : Bool) {d : Int} (hd : d < 0) :
    tally n d (bands u.runs (Run.wheelImage u moving)) = 0 := by
  rw [← count_wheel h hn hp]
  have hne (z : Int) : mag z ≠ d := by unfold mag; split <;> omega
  unfold observations
  apply Nat.add_eq_zero_iff.mpr
  constructor <;> apply (countFin_eq_zero_iff _).mpr <;> intro i <;>
    simp [Test.edge,Test.vert,wheel,hne]

theorem seed_uses_vertices (h : Checked u) (hn : n ≥ 1) (hp : 0 < u.size n)
    (s : Bool) (d : Nat) :
    tally n d (u.seeds s) =
    countFin (u.size n) (fun i => (seedTest u n s d).vert (atIdx u n i)) := by
  rw [← count_seeds h hn hp]
  unfold observations
  rw [Nat.add_eq_right]
  apply (countFin_eq_zero_iff _).mpr
  intro i
  rfl


theorem single_seed (h : Checked u) (hs : u.pair = false) (hn : n ≥ 1) (d : Nat) :
    tally n d (u.seeds false) = (single u n).cntB d := by
  obtain ⟨hp,_,hb,hb'⟩ := single_params h hs hn
  rw [seed_uses_vertices h hn (by omega)]
  apply countFin_congr
  intro i
  have hl := safe_vertex h hn i
  have he := decode_base h hn i
  unfold SingleTemplate.seed
  rw [decode_high h hn]
  change _ = decide ((if (atIdx u n i).1 then (single u n).base i - (ev n u.b).toNat
    else u.size n + (ev n u.b).toNat - (single u n).base i) = d)
  apply decide_eq_decide
  cases hh : (atIdx u n i).1 <;>
    simp [floorBase,ceilingBase,hs,hh,highOff,lowOff,top] at hl ⊢ <;> omega

theorem single_delta (h : Checked u) (hs : u.pair = false) (hn : n ≥ 1) (d : Nat) :
    (single u n).cntB d + (if d ≥ u.size n then (single u n).cntM (d - u.size n) else 0) =
    (single u n).cntM d + (if 2 * u.size n + 1 ≤ d ∧ d ≤ 3 * u.size n then 1 else 0) := by
  have hp : u.size n > 0 := Nat.lt_of_lt_of_le (by decide) (single_params h hs hn).1
  have hd := h.delta
  simp only [delta,hs,Bool.false_eq_true,↓reduceIte] at hd
  have eq := equalBands_sound hd hn d
  rw [tally_append,tally_append,tally_shift,ev_p,single_seed h hs hn,count_moving h hn hp] at eq
  have hshift : tally n ((d : Int) - u.size n) u.R =
      if d ≥ u.size n then (single u n).cntM (d - u.size n) else 0 := by
    split
    · next e => rw [← Int.natCast_sub e,count_moving h hn hp]
    · exact negative_weight h hn hp true (by omega)
  rw [hshift] at eq
  rw [eq]
  congr 1
  simp [tally,List.countP_cons]
  split <;> split <;> omega

theorem single_sound (hs : u.pair = false) (hc : checkFamily u = true)
    (n : Nat) (hn : n ≥ 1) :
    (single u n).Valid (single_params (checked hc) hs hn).1 := by
  have h := checked hc
  obtain ⟨hp,ha,hb,hb'⟩ := single_params h hs hn
  have hw := fun d : Fin (2*u.size n+1) => wheel_eq h hn (by omega) d.val
  obtain ⟨hi,he⟩ := (single u n).fromWheel hw
  refine ⟨ha,?_,?_,hi,he,hw,fun d => single_delta h hs hn d.val⟩
  · change (ev n u.b).toNat < u.size n
    omega
  · intro i
    have hl := safe_vertex h hn i
    cases hh : (atIdx u n i).1 <;>
      simp [single,code,floorBase,ceilingBase,hs,hh] at hl ⊢ <;> omega

theorem paired_counts (h : Checked u) (hs : u.pair = true) (hn : n ≥ 1) (d : Nat) :
    (paired u n).cntF d = (single u n).cntF d ∧
    (paired u n).cntR d = (single u n).cntM d := by
  have ha : (single u n).a = 0 := (paired_params h hs hn).2.2.1
  have hz (a : Nat) : natAbsDiff a 0 = a := by simp [natAbsDiff]
  simp only [SingleTemplate.cntF,SingleTemplate.cntM,ha,hz]
  exact ⟨rfl,rfl⟩

theorem paired_seed (h : Checked u) (hs : u.pair = true) (hn : n ≥ 1)
    (s : Bool) (d : Nat) :
    tally n d (u.seeds s) = countFin (u.size n) (fun i =>
      decide ((if s then (paired u n).seedC i else (paired u n).seedB i) = d)) := by
  obtain ⟨hp,_,_,hb,hbc,hc⟩ := paired_params h hs hn
  rw [seed_uses_vertices h hn (by omega)]
  apply countFin_congr
  intro i
  have hl := safe_vertex h hn i
  have he : ((paired u n).base i : Int) = (atIdx u n i).2 := decode_base h hn i
  have hh : (paired u n).isHigh i = (atIdx u n i).1 := decode_high h hn i
  have eb : (paired u n).b = (ev n u.b).toNat := rfl
  have ec : (paired u n).c = (ev n u.c).toNat := rfl
  apply decide_eq_decide
  cases s <;> cases hv : (atIdx u n i).1 <;>
    simp [floorBase,ceilingBase,highOff,lowOff,top,PairedTemplate.seedB,PairedTemplate.seedC,
      hs,hh,hv,eb,ec] at hl ⊢ <;> omega

theorem paired_delta (h : Checked u) (hs : u.pair = true) (hn : n ≥ 1) (d : Nat) :
    (paired u n).cntSeeds d = (paired u n).cntR d +
      (if d ≥ 2*u.size n then (paired u n).cntF (d - 2*u.size n) else 0) := by
  have hp : u.size n > 0 := Nat.lt_of_lt_of_le (by decide) (paired_params h hs hn).1
  have hd := h.delta
  simp only [delta,hs,↓reduceIte] at hd
  have eq := equalBands_sound hd hn d
  rw [tally_append,tally_append,tally_shift,ev_m,paired_seed h hs hn,paired_seed h hs hn,
      count_moving h hn hp] at eq
  simp only [Bool.false_eq_true,↓reduceIte] at eq
  unfold PairedTemplate.cntSeeds
  rw [eq,(paired_counts h hs hn d).2]
  congr 1
  split
  · next e =>
    rw [show (d : Int) - 2 * (u.size n : Int) = ↑(d - 2*u.size n : Nat) by omega,
      count_fixed h hn hp,(paired_counts h hs hn _).1]
  · exact negative_weight h hn hp false (by omega)

theorem paired_sound (hs : u.pair = true) (hc : checkFamily u = true)
    (n : Nat) (hn : n ≥ 1) :
    (paired u n).Valid (paired_params (checked hc) hs hn).1
      (paired_params (checked hc) hs hn).2.1 := by
  have h := checked hc
  obtain ⟨hp,_,_,hb,hbc,hc'⟩ := paired_params h hs hn
  have hw (d : Fin (2*u.size n+1)) : (paired u n).cntF d.val + (paired u n).cntR d.val =
      if 1 ≤ d.val ∧ d.val ≤ 2*u.size n then 1 else 0 := by
    rw [(paired_counts h hs hn _).1,(paired_counts h hs hn _).2]
    exact wheel_eq h hn (by omega) _
  have eb : (paired u n).b = (ev n u.b).toNat := rfl
  have ec : (paired u n).c = (ev n u.c).toNat := rfl
  have hi (i) : (paired u n).isHigh i = (atIdx u n i).1 := decode_high h hn i
  have he (i) : ((paired u n).base i : Int) = (atIdx u n i).2 := decode_base h hn i
  refine ⟨by omega,by omega,by omega,?_,?_,((paired u n).fromWheel hw).1,?_,hw,
    fun d => paired_delta h hs hn d.val⟩
  · intro i hl
    rw [hi] at hl
    have hv := safe_vertex h hn i
    simp [floorBase,ceilingBase,hs,hl] at hv
    have e := he i
    omega
  · intro i hl
    rw [hi] at hl
    have hv := safe_vertex h hn i
    simp [floorBase,ceilingBase,hs,hl] at hv
    have e := he i
    omega
  · intro i
    have hm := safe_edge h hn i
    dsimp only at hm
    rw [← hi i,← hi (SingleTemplate.nextIdx i),← he i,← he (SingleTemplate.nextIdx i)] at hm
    constructor
    · intro e
      have hv := hm.1 e
      change (paired u n).base i < (paired u n).base (SingleTemplate.nextIdx i)
      omega
    · intro e
      have hv := hm.2 e
      change (paired u n).base (SingleTemplate.nextIdx i) < (paired u n).base i
      omega

end ConeGraceful.Affine
