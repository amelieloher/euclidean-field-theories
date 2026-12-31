module

public import SigmaModel.Proofs.Step.Nominal.EnergyRows
public import SigmaModel.Proofs.Step.FoldSums.Grouping
public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The affine test of a square of spin differences (EnergyTerms, L2068–L2074). -/

public section

namespace SigmaModel.Away

private theorem tilt_inner {n : ℕ} {e v : Amb n} (hf : IsFrame e v) (a b : ℝ) :
    inner ℝ (tilt hf a : Amb n) (tilt hf b : Amb n) = Real.cos (a - b) := by
  have he : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, hf.norm_e, one_pow]
  have hv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hf.norm_v, one_pow]
  have hve : inner ℝ v e = 0 := (real_inner_comm _ _).trans hf.orth
  simp only [tilt, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he, hv, hf.orth, hve, mul_one, mul_zero, add_zero, zero_add]
  rw [Real.cos_sub]
  ac_rfl

private theorem cos_line_second (a : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.cos (t * a)) 0 = -a ^ 2 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (t * a))
      (-Real.sin (t * a) * a) t := by
    simpa using ((hasDerivAt_id t).mul_const a).cos
  have hd' (t : ℝ) : HasDerivAt (fun t : ℝ => -Real.sin (t * a) * a)
      (-(Real.cos (t * a) * a) * a) t := by
    simpa using (((hasDerivAt_id t).mul_const a).sin.neg.mul_const a)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (fun t : ℝ => Real.cos (t * a)) =
      fun t => -Real.sin (t * a) * a := funext fun t => (hd t).deriv
  rw [he, (hd' 0).deriv]
  simp
  ring

/-- The second derivative at alignment of the scalar product of two spin differences. -/
theorem chord_inner_second {n : ℕ} {e v : Amb n} (hf : IsFrame e v) (a b c d : ℝ) :
    let f := fun t : ℝ =>
      inner ℝ ((tilt hf (t*a) : Amb n) - tilt hf (t*b))
        ((tilt hf (t*c) : Amb n) - tilt hf (t*d))
    ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 = 2*(a-b)*(c-d) := by
  let h (z : ℝ) := fun t : ℝ => Real.cos (t*z)
  have hs (z : ℝ) : ContDiffAt ℝ 2 (h z) 0 :=
    Real.contDiff_cos.contDiffAt.comp 0 (contDiffAt_id.mul contDiffAt_const)
  have he : (fun t : ℝ =>
      inner ℝ ((tilt hf (t*a) : Amb n) - tilt hf (t*b))
        ((tilt hf (t*c) : Amb n) - tilt hf (t*d))) =
      h (a-c) - h (a-d) - h (b-c) + h (b-d) := by
    funext t
    simp only [inner_sub_left, inner_sub_right, tilt_inner, Pi.add_apply, Pi.sub_apply, h]
    rw [show t*a-t*c = t*(a-c) by ring, show t*a-t*d = t*(a-d) by ring,
      show t*b-t*c = t*(b-c) by ring, show t*b-t*d = t*(b-d) by ring]
    ring
  dsimp only
  rw [he]
  refine ⟨(((hs _).sub (hs _)).sub (hs _)).add (hs _), ?_⟩
  have h₁ : ContDiffAt ℝ 2 (h (a-c) - h (a-d)) 0 := (hs _).sub (hs _)
  have h₂ : ContDiffAt ℝ 2 (h (a-c) - h (a-d) - h (b-c)) 0 := h₁.sub (hs _)
  rw [iteratedDeriv_add h₂ (hs (b-d)),
    iteratedDeriv_sub h₁ (hs (b-c)), iteratedDeriv_sub (hs (a-c)) (hs (a-d))]
  simp only [h, cos_line_second]
  ring

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem sym_coordinate (γ : Bool × Bool × Bool) (x : Lattice) (μ : Fin 2) :
    symMap γ x μ = (if (if μ = 0 then γ.2.1 else γ.2.2) then -1 else 1) *
      (if γ.1 then x (1-μ) else x μ) := by
  rcases γ with ⟨a,b,c⟩
  fin_cases μ <;> cases a <;> cases b <;> cases c <;>
    simp [symMap, toLattice, toPlane, sqMap, coordInt] <;> exact Int.cast_id

private theorem sym_increment (γ : Bool × Bool × Bool) (Y : Lattice)
    (f : EdgeOf Lattice) (μ : Fin 2) :
    ((Y + symMap γ (Periods.plane.tip f - Y)) μ - Y μ : ℤ) -
        ((Y + symMap γ (f.1 - Y)) μ - Y μ : ℤ) =
      symMap γ (unitStep f.2) μ := by
  simp only [Pi.add_apply, add_sub_cancel_left, Periods.tip, Periods.step, Periods.plane,
    sym_coordinate, Pi.sub_apply]
  split_ifs <;> simp

private theorem turned_inner_test (μ : Fin 2) (Y : Lattice) (γ : Bool × Bool × Bool)
    (f h : EdgeOf Lattice) :
    let F := fun t : ℝ => inner ℝ
      (Periods.plane.diff (Restoration.turned γ Y
        (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) f)
      (Periods.plane.diff (Restoration.turned γ Y
        (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) h)
    ContDiffAt ℝ 2 F 0 ∧
      iteratedDeriv 2 F 0 =
        2 * (symMap γ (unitStep f.2) μ : ℝ) * (symMap γ (unitStep h.2) μ : ℝ) := by
  let a (z : Lattice) : ℝ := ((Y + symMap γ (z - Y)) μ - Y μ : ℤ)
  have hinc (f : EdgeOf Lattice) :
      a (Periods.plane.tip f) - a f.1 = (symMap γ (unitStep f.2) μ : ℝ) := by
    dsimp only [a]
    exact_mod_cast sym_increment γ Y f μ
  have ht := chord_inner_second R.frame (a (Periods.plane.tip f)) (a f.1)
    (a (Periods.plane.tip h)) (a h.1)
  dsimp only at ht ⊢
  rw [← hinc f, ← hinc h]
  exact ht

private theorem sym_unit_average (S : Finset (Bool × Bool × Bool))
    (hs : S = Finset.univ ∨ S = turnCodes) (μ i j : Fin 2) :
    (∑ γ ∈ S, 2 * (symMap γ (unitStep i) μ : ℝ) *
      (symMap γ (unitStep j) μ : ℝ)) / S.card = if i = j then 1 else 0 := by
  classical
  rcases hs with rfl | rfl
  all_goals
    fin_cases μ <;> fin_cases i <;> fin_cases j <;>
      norm_num [turnCodes, Fintype.sum_prod_type, Fintype.card_prod, sym_coordinate, unitStep,
        Pi.single_apply]

/-- Each averaged square has a second affine derivative equal to its energy coefficient
when the two input edges have the same direction. -/
theorem average_square_test (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (μ : Fin 2) (Y : Lattice) (e f h : EdgeOf Lattice) :
    let F := fun t : ℝ =>
      R.squareAvg Y e f h (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))
    let a := coarseEndWeight Periods.plane e Y / 2 *
      ((if f = e ∧ h = e then R.geom.c₀ else 0) +
        R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2 *
        R.geom.edge R.lvl (toPlane (h.1-e.1)) e.2 h.2)
    ContDiffAt ℝ 2 F 0 ∧ iteratedDeriv 2 F 0 = a * (if f.2 = h.2 then 1 else 0) := by
  classical
  let q (t : ℝ) := fun x : Lattice => tilt R.frame (t * (x μ - Y μ : ℤ))
  let a := coarseEndWeight Periods.plane e Y / 2 *
      ((if f = e ∧ h = e then R.geom.c₀ else 0) +
        R.geom.edge R.lvl (toPlane (f.1-e.1)) e.2 f.2 *
        R.geom.edge R.lvl (toPlane (h.1-e.1)) e.2 h.2)
  let F (γ : Bool × Bool × Bool) (t : ℝ) :=
    inner ℝ (Periods.plane.diff (Restoration.turned γ Y (q t)) f)
      (Periods.plane.diff (Restoration.turned γ Y (q t)) h)
  have hF γ := turned_inner_test R μ Y γ f h
  have hfun : (fun t => R.squareAvg Y e f h (q t)) =
      fun t => a * (∑ γ ∈ R.sym, F γ t) / R.sym.card := by
    funext t
    unfold Restoration.squareAvg
    have he (γ : Bool × Bool × Bool) :
        R.squarePart Y e f h (Restoration.turned γ Y (q t)) = a * F γ t := by
      unfold Restoration.squarePart Restoration.rootPart a F
      split_ifs with h'
      · rw [h'.1, h'.2, real_inner_self_eq_norm_sq]
        ring
      · ring
    simp only [he, ← Finset.mul_sum]
  have hsum : ContDiffAt ℝ 2 (fun t => ∑ γ ∈ R.sym, F γ t) 0 :=
    ContDiffAt.sum fun γ _ => (hF γ).1
  change ContDiffAt ℝ 2 (fun t => R.squareAvg Y e f h (q t)) 0 ∧
    iteratedDeriv 2 (fun t => R.squareAvg Y e f h (q t)) 0 = _
  rw [hfun]
  refine ⟨(contDiffAt_const.mul hsum).div_const _, ?_⟩
  have he : (fun t => a * (∑ γ ∈ R.sym, F γ t) / (R.sym.card : ℝ)) =
      fun t => (a / (R.sym.card : ℝ)) * (∑ γ ∈ R.sym, F γ t) := by
    funext t
    ring
  rw [he, iteratedDeriv_const_mul _ hsum]
  have he' : (fun t => ∑ γ ∈ R.sym, F γ t) = ∑ γ ∈ R.sym, F γ := by
    funext t
    simp [Finset.sum_apply]
  rw [he', iteratedDeriv_sum (fun γ _ => (hF γ).1)]
  simp_rw [fun γ => (hF γ).2]
  rw [show (a / (R.sym.card : ℝ)) * (∑ γ ∈ R.sym, 2 *
      (symMap γ (unitStep f.2) μ : ℝ) * (symMap γ (unitStep h.2) μ : ℝ)) =
      a * ((∑ γ ∈ R.sym, 2 * (symMap γ (unitStep f.2) μ : ℝ) *
        (symMap γ (unitStep h.2) μ : ℝ)) / R.sym.card) by ring,
    sym_unit_average R.sym hs]

open Classical ChangeBoundsProof Nominal

/-- The key of an individual energy square. -/
noncomputable def squareKey (Y : Lattice) (l : EnergyLabel) :
    Finset Lattice × Finset (EdgeOf Lattice) :=
  (Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2), R.squareGraph Y l.2.1 l.2.2)

/-- The affine coefficient before collecting squares with the same graph. -/
@[expose] noncomputable def slopeAtom (Y : Lattice) (l : EnergyLabel) : ℝ :=
  energyCoeff R Y l * (if l.2.1.2 = l.2.2.2 then 1 else 0)

private theorem identity_mem (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) :
    (false,false,false) ∈ R.sym := by
  rcases hs with h | h <;> rw [h] <;> simp [turnCodes]

private theorem identity_sym (x : Lattice) : symMap (false,false,false) x = x := by
  ext μ
  fin_cases μ <;> simp [sym_coordinate]

private theorem atom_finite (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    ∃ S : Finset EnergyLabel, ∀ l, squareKey R Y l = (P,E) →
      l ∉ S → coarseEndWeight Periods.plane l.1 Y = 0 := by
  let U := P ×ˢ (Finset.univ : Finset (Fin 2))
  refine ⟨R.star Y ×ˢ (U ×ˢ U), ?_⟩
  intro l hk hl
  have hk₁ := congrArg Prod.fst hk
  change Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P at hk₁
  have hr := squareGraph_reads R Y l.2.1 l.2.2 (identity_mem R hs)
  simp only [identity_sym, add_sub_cancel] at hr
  have hf : l.2.1.1 ∈ P := hk₁ ▸ hr.1
  have hh : l.2.2.1 ∈ P := hk₁ ▸ hr.2.2.1
  have hstar : l.1 ∉ R.star Y := by
    intro he
    apply hl
    simp [U, he, hf, hh]
  have hn : ¬(l.1.1 = Y ∨ Periods.plane.tip l.1 = Y) :=
    fun h => hstar ((star_mem R Y l.1).mpr h)
  simp [coarseEndWeight, not_or.mp hn]

private theorem grouped_slope_real (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (μ : Fin 2) (Y : Lattice) (p : Finset Lattice × Finset (EdgeOf Lattice)) :
    let f (t : ℝ) := ∑' l : EnergyLabel,
      if squareKey R Y l = p then R.squareAvg Y l.1 l.2.1 l.2.2
        (fun x => tilt R.frame (t * (x μ - Y μ : ℤ))) else 0
    ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 =
      ∑' l, if squareKey R Y l = p then slopeAtom R Y l else 0 := by
  obtain ⟨S,hS⟩ := atom_finite R hs Y p.1 p.2
  have hp : (p.1,p.2) = p := rfl
  rw [hp] at hS
  let f (l : EnergyLabel) (t : ℝ) :=
    if squareKey R Y l = p then R.squareAvg Y l.1 l.2.1 l.2.2
        (fun x => tilt R.frame (t * (x μ - Y μ : ℤ))) else 0
  let a (l : EnergyLabel) := if squareKey R Y l = p then slopeAtom R Y l else 0
  have hzero l (hl : l ∉ S) : f l = 0 ∧ a l = 0 := by
    by_cases hk : squareKey R Y l = p
    · have hw := hS l hk hl
      constructor
      · funext t
        simp [f, hk, Restoration.squareAvg, Restoration.squarePart,
          Restoration.rootPart, hw]
      · simp [a, hk, slopeAtom, energyCoeff, hw]
    · exact ⟨by funext t; simp [f, hk], by simp [a, hk]⟩
  have hfin : (fun t => ∑' l, f l t) = ∑ l ∈ S, f l := by
    funext t
    rw [Finset.sum_apply]
    exact tsum_eq_sum fun l hl => by rw [(hzero l hl).1]; rfl
  have htest l : ContDiffAt ℝ 2 (f l) 0 ∧ iteratedDeriv 2 (f l) 0 = a l := by
    by_cases hk : squareKey R Y l = p
    · simpa [f, a, hk, slopeAtom, energyCoeff] using
        average_square_test R hs μ Y l.1 l.2.1 l.2.2
    · simp [f, a, hk, contDiffAt_const]
  change ContDiffAt ℝ 2 (fun t => ∑' l, f l t) 0 ∧
    iteratedDeriv 2 (fun t => ∑' l, f l t) 0 = ∑' l, a l
  rw [hfin, iteratedDeriv_sum (fun l _ => (htest l).1),
    tsum_eq_sum (s := S) (fun l hl => (hzero l hl).2)]
  refine ⟨?_, Finset.sum_congr rfl fun l _ => (htest l).2⟩
  have he : (∑ l ∈ S, f l) = fun t => ∑ l ∈ S, f l t := by
    funext t
    simp [Finset.sum_apply]
  rw [he]
  exact ContDiffAt.sum fun l _ => (htest l).1

/-- The affine test commutes with the finite fibre of the graph grouping. -/
theorem grouped_slope (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (μ : Fin 2) (Y : Lattice) (p : Finset Lattice × Finset (EdgeOf Lattice)) :
    R.testSlope μ Y (R.energyRaw Y p.1 p.2) =
      ((∑' l, if squareKey R Y l = p then slopeAtom R Y l else 0 : ℝ) : 𝕜) := by
  let f (t : ℝ) := ∑' l : EnergyLabel,
    if squareKey R Y l = p then R.squareAvg Y l.1 l.2.1 l.2.2
      (fun x => tilt R.frame (t * (x μ - Y μ : ℤ))) else 0
  have hf : ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 =
      ∑' l, if squareKey R Y l = p then slopeAtom R Y l else 0 :=
    grouped_slope_real R hs μ Y p
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  have he : (fun t : ℝ => R.energyRaw Y p.1 p.2
      (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) = L ∘ f := by
    funext t
    unfold Restoration.energyRaw f
    congr 1
    apply tsum_congr
    intro l
    have hk : squareKey R Y l = p ↔
        Periods.plane.sites p.2 = p.1 ∧ R.squareGraph Y l.2.1 l.2.2 = p.2 := by
      unfold squareKey
      rw [← Prod.mk.eta (p := p), Prod.mk.injEq]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> simpa [h₂] using And.intro h₁ h₂
    simp only [hk]
  unfold Restoration.testSlope
  rw [he, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf.1 le_rfl]
  change L (iteratedFDeriv ℝ 2 f 0 (fun _ => 1)) = _
  rw [← iteratedDeriv_eq_iteratedFDeriv, hf.2]
  rfl

end SigmaModel.Away
