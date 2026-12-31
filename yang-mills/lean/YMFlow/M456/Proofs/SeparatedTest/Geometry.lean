module

public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11

/-!
# l.separatedtest, helper: the cube around `R̄e₄` (13:394-400)

The root `w = R̄e₄` of the torus, the box `Y = [-a,a]⁴` of `ℤ⁴`, the plaquettes `(y, pl)` (`y ∈ Y`) and
`q₀ = (-R̄e₄, pl)` in the coordinates of `w` (`plaqAt w q₀` is the plaquette at the origin); the cube of
radius `s` around `w` is disjoint from `Y_R` when `s + R < R̄` and `2(R̄ + s) ≤ L`; the variables `Z_p` of the
plaquettes of the cube of radius `s` depend only on the links of that cube.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- `R̄e₄`. -/
def eR (Rb : ℕ) : Pt ℤ := fun i => if i = 3 then (Rb : ℤ) else 0

/-- The root `w = R̄e₄` of the torus. -/
def wpt (L : ℕ+) (Rb : ℕ) : Pt (Torus L) := proj L (eR Rb)

/-- The plaquette `p = q₀` at the origin, in the coordinates of `w`. -/
def q0 (Rb : ℕ) : Plaq ℤ := (-eR Rb, plane12)

theorem mem_Ycube {a : ℕ} {y : Pt ℤ} : y ∈ Lib.Torus.cubeN a ↔ ∀ i, |y i| ≤ a := by
  simp [Lib.Torus.cubeN, Fintype.mem_piFinset, abs_le]

/-- The size of the box lies between `R⁴` and `(3R̄)⁴`, from the library's count of the links of the box. -/
theorem card_Ycube_bounds {R Rb a : ℕ} (hR : R ≤ a) (ha : 2 * a + 1 ≤ 3 * Rb) :
    R ^ 4 ≤ (Lib.Torus.cubeN a).card ∧ (Lib.Torus.cubeN a).card ≤ (3 * Rb) ^ 4 := by
  have h := Lib.Graphs.card_ballLinks a
  rw [ballLinks, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  have h1 : R ^ 4 ≤ (2 * a + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (2 * a + 1) ^ 4 ≤ (3 * Rb) ^ 4 := Nat.pow_le_pow_left ha 4
  unfold Lib.Torus.cubeN
  constructor <;> linarith

theorem plaqAt_q0 (Rb : ℕ) : plaqAt (wpt L Rb) (q0 Rb) = plaq0 L := by
  simp only [plaqAt, wpt, q0, plaq0]
  rw [← Lib.Misc.proj_add, add_neg_cancel]
  ext i <;> simp [proj]

/-- The vertices of the plaquette `(y, pl)` lie in the box of radius `b` when `|y_k| + 1 ≤ b`. -/
theorem plaqWithin_box {y : Pt ℤ} {b : ℕ} (h : ∀ k, |y k| + 1 ≤ b) :
    PlaqWithin (InCube 0 b) (y, plane12) := by
  have hv : ∀ δ : Pt ℤ, (∀ α, 0 ≤ δ α ∧ δ α ≤ 1) → InCube 0 b (y + δ) := by
    intro δ hδ α
    have h1 := h α
    have h2 := hδ α
    simp only [Pi.add_apply, Pi.zero_apply, sub_zero]
    rw [abs_le] at *
    constructor <;> linarith [abs_nonneg (y α), le_abs_self (y α), neg_abs_le (y α)]
  have u0 : ∀ i α, 0 ≤ (unit i : Pt ℤ) α ∧ (unit i : Pt ℤ) α ≤ 1 := by
    intro i α; simp only [unit, Pi.single_apply]; split_ifs <;> simp
  have u01 : ∀ α : Dir, 0 ≤ ((unit 0 + unit 1 : Pt ℤ) α) ∧ (unit 0 + unit 1 : Pt ℤ) α ≤ 1 := by
    intro α; fin_cases α <;> simp [unit]
  have u10 : ∀ α : Dir, 0 ≤ ((unit 1 + unit 0 : Pt ℤ) α) ∧ (unit 1 + unit 0 : Pt ℤ) α ≤ 1 := by
    intro α; fin_cases α <;> simp [unit]
  have h0 : InCube 0 b y := by simpa using hv 0 (fun α => by simp)
  intro k
  fin_cases k
  · exact ⟨h0, hv _ (u0 _)⟩
  · refine ⟨hv _ (u0 _), ?_⟩
    have := hv _ u01
    simpa [Plaq.links, Link.tgt, plane12, add_assoc] using this
  · refine ⟨hv _ (u0 _), ?_⟩
    have := hv _ u10
    simpa [Plaq.links, Link.tgt, plane12, add_assoc] using this
  · exact ⟨h0, hv _ (u0 _)⟩

theorem plaqWithin_mono {P Q : Pt ℤ → Prop} (h : ∀ x, P x → Q x) {q : Plaq ℤ} (hq : PlaqWithin P q) :
    PlaqWithin Q q := fun k => ⟨h _ (hq k).1, h _ (hq k).2⟩

/-- The plaquettes of `Y` and `q₀` lie in the box of radius `R̄ + 1` when `a ≤ R̄`. -/
theorem plaqWithin_Y {a Rb : ℕ} (har : a ≤ Rb) {y : Pt ℤ} (hy : y ∈ Lib.Torus.cubeN a) :
    PlaqWithin (InCube 0 (a + 1)) (y, plane12) ∧ PlaqWithin (InCube 0 (Rb + 1)) (y, plane12) := by
  rw [mem_Ycube] at hy
  refine ⟨plaqWithin_box fun k => ?_, plaqWithin_box fun k => ?_⟩
  · have := hy k; push_cast; linarith
  · have := hy k; push_cast; have : (a : ℤ) ≤ Rb := by exact_mod_cast har
    linarith

/-- The links of `plaqAt w q` in the coordinates of `w`. -/
theorem links_plaqAt (w : Pt (Torus L)) (q : Plaq ℤ) (k : Fin 4) :
    (plaqAt w q).links k = (w + proj L (q.links k).1, (q.links k).2) ∧
      ((plaqAt w q).links k).tgt = w + proj L (q.links k).tgt := by
  fin_cases k <;> simp [plaqAt, Plaq.links, Link.tgt, Lib.Misc.proj_add, Lib.Misc.proj_unit, add_assoc]

theorem inCubeT_of {o : Pt (Torus L)} {s : ℕ} {v : Pt ℤ} (hv : InCube 0 s v) : InCubeT o s (o + proj L v) :=
  ⟨v, fun α => by simpa using hv α, rfl⟩

/-- The links of a plaquette of the box of radius `s` are links of the cube of radius `s` around `w`. -/
theorem links_mem_cube (w : Pt (Torus L)) {s : ℕ} {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 s) q) (k : Fin 4) :
    (plaqAt w q).links k ∈ linksWithin (InCubeT w s) := by
  obtain ⟨h1, h2⟩ := links_plaqAt w q k
  refine ⟨?_, ?_⟩
  · rw [h1]; exact inCubeT_of (hq k).1
  · rw [h2]; exact inCubeT_of (hq k).2

/-- The cube of radius `s` around `R̄e₄` is disjoint from `Y_R` (13:394). -/
theorem cube_disjoint {Rb s R : ℕ} (h1 : s + R < Rb) (h2 : 2 * (Rb + s) ≤ (L : ℕ)) :
    ∀ x, InCubeT (wpt L Rb) s x → x ∉ centredCubeT R := by
  rintro x ⟨v, hv, rfl⟩ hx
  have h3 := hx 3
  have e : (wpt L Rb + proj L v) 3 = (((Rb : ℤ) + v 3 : ℤ) : Torus L) := by
    simp [wpt, proj, eR]
  rw [e] at h3
  change (ZMod.valMinAbs (((Rb : ℤ) + v 3 : ℤ) : ZMod (L : ℕ))).natAbs ≤ R at h3
  have hv3 := abs_le.1 (hv 3)
  rw [Lib.Torus.valMinAbs_intCast_of_mem] at h3
  · omega
  · omega
  · omega

theorem hol_congr {R : Type} [CommRing R] {U U' : Link R → SU N} {p : Plaq R}
    (h : ∀ k, U (p.links k) = U' (p.links k)) : hol U p = hol U' p := by
  have h0 : U (p.1, p.2.1.1) = U' (p.1, p.2.1.1) := h 0
  have h1 : U (p.1 + unit p.2.1.1, p.2.1.2) = U' (p.1 + unit p.2.1.1, p.2.1.2) := h 1
  have h2 : U (p.1 + unit p.2.1.2, p.2.1.1) = U' (p.1 + unit p.2.1.2, p.2.1.1) := h 2
  have h3 : U (p.1, p.2.1.2) = U' (p.1, p.2.1.2) := h 3
  unfold hol
  rw [h0, h1, h2, h3]

theorem segPos_congr {R G : Type} [CommRing R] [Group G] {U U' : Link R → G} {p : Pt R} {i : Dir} :
    ∀ n : ℕ, (∀ t : ℕ, t < n → U (p + (t : R) • unit i, i) = U' (p + (t : R) • unit i, i)) →
      segPos U p i n = segPos U' p i n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [segPos]
    rw [segPos_congr n fun t ht => h t (by omega), h n (by omega)]

theorem segNeg_congr {R G : Type} [CommRing R] [Group G] {U U' : Link R → G} {p : Pt R} {i : Dir} :
    ∀ n : ℕ, (∀ t : ℕ, t < n → U (p - ((t + 1 : ℕ) : R) • unit i, i) = U' (p - ((t + 1 : ℕ) : R) • unit i, i)) →
      segNeg U p i n = segNeg U' p i n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [segNeg]
    rw [segNeg_congr n fun t ht => h t (by omega), h n (by omega)]

theorem pathPt_apply {R : Type} [CommRing R] (o : Pt R) (z : Pt ℤ) (k : ℕ) (α : Dir) :
    pathPt o z k α = o α + ((if (α : ℕ) < k then z α else 0 : ℤ) : R) := by
  simp only [pathPt, Pi.add_apply, Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single α]
  · simp only [unit]
    split_ifs <;> simp
  · intro l _ hl
    simp only [unit]
    split_ifs <;> simp [Ne.symm hl]
  · simp

private theorem inCubeT_pt {o x : Pt (Torus L)} {s : ℕ} (v : Pt ℤ) (hv : ∀ α, |v α| ≤ s)
    (hx : ∀ α, x α = o α + ((v α : ℤ) : Torus L)) : InCubeT o s x :=
  ⟨v, hv, funext fun α => by rw [hx α]; simp [proj]⟩

private theorem seg_congr {G : Type} [Group G] {o : Pt (Torus L)} {s : ℕ} {z : Pt ℤ} (hz : ∀ α, |z α| ≤ s)
    {U U' : Link (Torus L) → G} (hU : ∀ e ∈ linksWithin (InCubeT o s), U e = U' e) (k : Dir) :
    segProd U (pathPt o z k) k (z k) = segProd U' (pathPt o z k) k (z k) := by
  have hzk := abs_le.1 (hz k)
  unfold segProd
  split_ifs with h0
  · refine segPos_congr _ fun t ht => hU _ ⟨?_, ?_⟩
    · refine inCubeT_pt (fun α : Dir => (if (α : ℕ) < (k : ℕ) then z α else 0) + if α = k then (t : ℤ) else 0)
        (fun α => ?_) (fun α => ?_)
      · by_cases h1 : (α : ℕ) < (k : ℕ)
        · have : α ≠ k := fun h => by subst h; omega
          simp [h1, this, hz α]
        · by_cases h2 : α = k
          · subst h2; simp only [h1, if_false, if_true, zero_add]; rw [abs_le]; omega
          · simp [h1, h2]
      · simp only [Pi.add_apply, pathPt_apply, Pi.smul_apply, unit, Pi.single_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
    · refine inCubeT_pt (fun α : Dir => (if (α : ℕ) < (k : ℕ) then z α else 0) + if α = k then (t : ℤ) + 1 else 0)
        (fun α => ?_) (fun α => ?_)
      · by_cases h1 : (α : ℕ) < (k : ℕ)
        · have : α ≠ k := fun h => by subst h; omega
          simp [h1, this, hz α]
        · by_cases h2 : α = k
          · subst h2; simp only [h1, if_false, if_true, zero_add]; rw [abs_le]; omega
          · simp [h1, h2]
      · simp only [Link.tgt, Pi.add_apply, pathPt_apply, Pi.smul_apply, unit, Pi.single_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
  · refine segNeg_congr _ fun t ht => hU _ ⟨?_, ?_⟩
    · refine inCubeT_pt (fun α : Dir => (if (α : ℕ) < (k : ℕ) then z α else 0) - if α = k then (t : ℤ) + 1 else 0)
        (fun α => ?_) (fun α => ?_)
      · by_cases h1 : (α : ℕ) < (k : ℕ)
        · have : α ≠ k := fun h => by subst h; omega
          simp [h1, this, hz α]
        · by_cases h2 : α = k
          · subst h2; simp only [h1, if_false, if_true, zero_sub, abs_neg]; rw [abs_le]; omega
          · simp [h1, h2]
      · simp only [Pi.sub_apply, pathPt_apply, Pi.smul_apply, unit, Pi.single_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
    · refine inCubeT_pt (fun α : Dir => (if (α : ℕ) < (k : ℕ) then z α else 0) - if α = k then (t : ℤ) else 0)
        (fun α => ?_) (fun α => ?_)
      · by_cases h1 : (α : ℕ) < (k : ℕ)
        · have : α ≠ k := fun h => by subst h; omega
          simp [h1, this, hz α]
        · by_cases h2 : α = k
          · subst h2; simp only [h1, if_false, if_true, zero_sub, abs_neg]; rw [abs_le]; omega
          · simp [h1, h2]
      · simp only [Link.tgt, Pi.add_apply, Pi.sub_apply, pathPt_apply, Pi.smul_apply, unit, Pi.single_apply,
          smul_eq_mul]
        split_ifs <;> push_cast <;> ring

/-- `U[o, o+z]` reads only the links of the cube of radius `s` around `o` when `|z_i| ≤ s`. -/
theorem pathProd_congr {G : Type} [Group G] {o : Pt (Torus L)} {s : ℕ} {z : Pt ℤ} (hz : ∀ α, |z α| ≤ s)
    {U U' : Link (Torus L) → G} (hU : ∀ e ∈ linksWithin (InCubeT o s), U e = U' e) :
    pathProd U o z = pathProd U' o z := by
  unfold pathProd
  rw [show segProd U (pathPt o z 0) 0 (z 0) = segProd U' (pathPt o z 0) 0 (z 0) from seg_congr hz hU 0,
    show segProd U (pathPt o z 1) 1 (z 1) = segProd U' (pathPt o z 1) 1 (z 1) from seg_congr hz hU 1,
    show segProd U (pathPt o z 2) 2 (z 2) = segProd U' (pathPt o z 2) 2 (z 2) from seg_congr hz hU 2,
    show segProd U (pathPt o z 3) 3 (z 3) = segProd U' (pathPt o z 3) 3 (z 3) from seg_congr hz hU 3]

/-- `Z_p` for a plaquette of the cube of radius `s` reads only the links of that cube. -/
theorem rootedPlaq_congr (α : ℝ) (w : Pt (Torus L)) {s : ℕ} {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 s) q)
    {U U' : Field (Torus L) (SU N)} (hU : ∀ e ∈ linksWithin (InCubeT w s), U e = U' e) :
    rootedPlaq α w s U (plaqAt w q) = rootedPlaq α w s U' (plaqAt w q) := by
  unfold rootedPlaq rootedField
  rw [Lib.Misc.hol_gaugeAct, Lib.Misc.hol_gaugeAct]
  have hg : torusTreeGauge w s U (plaqAt w q).1 = torusTreeGauge w s U' (plaqAt w q).1 := by
    unfold torusTreeGauge
    dsimp only
    split_ifs with h
    · exact pathProd_congr (fun β => by simpa using h β) hU
    · rfl
  rw [hg, hol_congr fun k => hU _ (links_mem_cube w hq k)]

end YMFlow.M456.Proofs.SeparatedTest
