module

public import SigmaModel.Proofs.Spin.Accumulation.Telescope
public import SigmaModel.Proofs.Spin.Accumulation.ScaleBudget
public import SigmaModel.Proofs.Spin.SameAncestor.PredictionRemainder
public import SigmaModel.Proofs.Spin.SameAncestor.Sharp

/-! Terminal prediction variance in `SpinVarianceAccumulation`, L3756–L3759. -/

public section

namespace SigmaModel.SpinAccumulation

open MeasureTheory SpinSameAncestor SpinPredictionBounds
open scoped NNReal ENNReal

noncomputable section

/-- Logarithmic depth for the zero-mass contraction. -/
theorem contraction_depth {ρ B h : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hB : 1 ≤ B) (hh : 1 ≤ h * (-Real.log ρ)) :
    ρ^⌈h*Real.log B⌉₊ ≤ B⁻¹ := by
  have hBpos : 0 < B := by linarith
  have hlog := Real.log_nonneg hB
  have hlogρ := Real.log_neg hρ hρ₁
  apply (Real.log_le_log_iff (by positivity) (inv_pos.mpr hBpos)).mp
  rw [Real.log_pow,Real.log_inv]
  have hce := Nat.le_ceil (h*Real.log B)
  nlinarith only [mul_le_mul_of_nonpos_right hce hlogρ.le,
    mul_le_mul_of_nonneg_right hh hlog]

private theorem lattice_norm_lower (z : Lattice) (hz : z ≠ 0) : 1 ≤ euclNorm z := by
  have h : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! hh
    apply hz
    funext k
    fin_cases k
    · exact hh.1
    · exact hh.2
  unfold euclNorm
  apply (Real.le_sqrt (by norm_num) (by positivity)).2
  rcases h with h | h
  · have hh : z 0 ≤ -1 ∨ 1 ≤ z 0 := by omega
    rcases hh with hh | hh
    · have h' : (z 0:ℝ) ≤ -1 := by exact_mod_cast hh
      nlinarith
    · have h' : (1:ℝ) ≤ z 0 := by exact_mod_cast hh
      nlinarith
  · have hh : z 1 ≤ -1 ∨ 1 ≤ z 1 := by omega
    rcases hh with hh | hh
    · have h' : (z 1:ℝ) ≤ -1 := by exact_mod_cast hh
      nlinarith
    · have h' : (1:ℝ) ≤ z 1 := by exact_mod_cast hh
      nlinarith

private theorem spin_chord_uniform {Ω : Type} [MeasurableSpace Ω] {S : Finset Lattice}
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Ω → Config S n)
    (hq : StronglyMeasurable q) (y o : S) :
    SpinLpLe μ 2 (fun z => (q z y : Amb n)-q z o) (2*euclNorm (y.1-o.1)) := by
  have hsm := ((continuous_subtype_val.comp (continuous_apply y)).comp_stronglyMeasurable hq).sub
    ((continuous_subtype_val.comp (continuous_apply o)).comp_stronglyMeasurable hq)
  apply SpinLpLe.uniform hsm
  intro z
  change ‖(q z y : Amb n)-q z o‖ ≤ _
  by_cases he : y = o
  · subst y
    simp only [sub_self,norm_zero]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg _)
  · have hd := lattice_norm_lower (y.1-o.1) (sub_ne_zero.mpr (fun h => he (Subtype.ext h)))
    have hb := norm_sub_le (q z y : Amb n) (q z o : Amb n)
    rw [show ‖(q z y : Amb n)‖ = 1 by simp,show ‖(q z o : Amb n)‖ = 1 by simp] at hb
    linarith

/-- Folded geometric differences are small at a common centre without
requiring any probabilistic chord estimate. -/
theorem common_companion_bound (n : ℕ) (hn : 3 ≤ n) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {S : Finset Lattice}
    (o : S) (r c δ : ℝ) (_hc : 0 < c) (_hδ : 0 ≤ δ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Ω → Config S n)
    (_hq : StronglyMeasurable q) (p p' : Lattice → ℝ),
    HasSum p 1 → HasSum p' 1 →
    StarLe c o.1 p R → StarLe c o.1 p' R →
    StarLe c o.1 (fun z => p z-p' z) δ →
    SpinLpLe μ 2 (fun z =>
      spinLinear 1 (spinSharp o r p) (Bg.ambientConfig (q z)) -
      spinLinear 1 (spinSharp o r p') (Bg.ambientConfig (q z))) (K*δ) := by
  obtain ⟨K,hK,H⟩ := companion_difference n 1 (by omega) R hR.le
  refine ⟨2*K,by positivity,?_⟩
  intro Ω _ S o r c δ hc hδ μ _ q hq p p' hp hp' hpr hpr' hd
  have h := H o r c δ hc hδ μ q hq 2 (by norm_num) 2 (by norm_num)
    (fun y => spin_chord_uniform μ q hq y o) p p' hp hp' hpr hpr' hd
  convert h using 1
  ring

/-- Cancellation of a zero-mass combination of nearly equal functions. -/
theorem terminal_combination {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω)
    (u : Lattice →₀ ℝ) (w : Lattice → ℝ) (F : Lattice → Ω → E)
    (t A R ε : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hz : u.sum (fun _ a => a) = 0)
    (hw : ∀ x ∈ u.support, |w x-t| ≤ ε)
    (hF : ∀ x ∈ u.support, SpinLpLe μ 2 (F x) A)
    (hd : ∀ x ∈ u.support, SpinLpLe μ 2 (F x-F 0) R) :
    SpinLpLe μ 2 (fun q => ∑ x ∈ u.support, (u x*w x) • F x q)
      (mass u*(R+ε*A)) := by
  have h1 := spinLpLe_sum μ (p := 2) (by norm_num) u.support u (fun x => F x-F 0)
    (fun _ => R) (fun _ _ => hR) hd
  have h1' : SpinLpLe μ 2 (fun q => ∑ x ∈ u.support, u x • (F x q-F 0 q))
      (mass u*R) := by
    convert h1 using 1
    rw [mass,Finsupp.sum,Finset.sum_mul]
  have h2 := spinLpLe_sum μ (p := 2) (by norm_num) u.support
    (fun x => u x*(w x-t)) F (fun _ => A) (fun _ _ => hA) hF
  have h2' := h2.mono (show (∑ x ∈ u.support, |u x*(w x-t)| *A) ≤ mass u*ε*A by
    rw [mass,Finsupp.sum,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw x hx) (abs_nonneg _)) hA)
  have hh := ((h1'.smul t).add (by norm_num) h2' (by positivity [mass_nonneg u])
    (by positivity [mass_nonneg u])).mono (show |t| *(mass u*R)+mass u*ε*A ≤
      mass u*(R+ε*A) by
    rw [abs_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_right ht' (mul_nonneg (mass_nonneg u) hR)])
  have he : (fun q => ∑ x ∈ u.support,(u x*w x) • F x q) =
      t • (fun q => ∑ x ∈ u.support,u x • (F x q-F 0 q)) +
      (fun q => ∑ x ∈ u.support,(u x*(w x-t)) • F x q) := by
    funext q
    simp only [Pi.add_apply,Pi.smul_apply,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    change ∑ x ∈ u.support,u x = 0 at hz
    rw [hz,zero_smul,smul_zero,sub_zero,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [smul_smul,← add_smul]
    congr 1
    ring
  rwa [he]

private theorem common_remainder_site {n m : ℕ} {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {β M A : ℝ}
    {X : TorusChain} (D : SpinPredictionData n 1 g b 0)
    (hmom : SpinPredictionMoments C B m β 2 M A X D) (o x : Lattice)
    (ho : ancestor g 0 x m = o)
    (z : spinWindow o (spinRadius 1 (b (0+m)))) (hz : z.1 = o) :
    SpinLpLe (X.locMarginal g b β (0+m)) 2
      (fun q => D.eval (X.per (0+m)) m x q -
        spinLinear 1 (spinSharp z (spinRadius 1 (b (0+m))) (predChain g C 0 m x))
          (Bg.ambientConfig (spinRestrict (X.per (0+m))
            (spinWindow o (spinRadius 1 (b (0+m)))) q))) (A*spinNoise (b (0+m))^3) := by
  subst o
  exact ((hmom m (by omega) x).2.2.1 z hz).1

/-- Prediction differences at the same terminal window. -/
theorem common_test_difference (n : ℕ) (hn : 3 ≤ n) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {g : ℕ → StepGrid} {b B : ℕ → ℝ}
      {C : ℕ → Lattice → Lattice → ℝ} {β M A c δ : ℝ} {m : ℕ} {X : TorusChain}
      (D : SpinPredictionData n 1 g b 0)
      (_hmom : SpinPredictionMoments C B m β 2 M A X D)
      (_hA : 0 ≤ A) (_hc : 0 < c) (_hδ : 0 ≤ δ)
      [IsProbabilityMeasure (X.locMarginal (n := n) g b β (0+m))]
      (x y : Lattice) (_hxy : ancestor g 0 x m = ancestor g 0 y m)
      (_hx : HasSum (predChain g C 0 m x) 1) (_hy : HasSum (predChain g C 0 m y) 1)
      (_hrx : StarLe c (ancestor g 0 x m) (predChain g C 0 m x) R)
      (_hry : StarLe c (ancestor g 0 y m) (predChain g C 0 m y) R)
      (_hd : StarLe c (ancestor g 0 x m)
        (fun z => predChain g C 0 m x z-predChain g C 0 m y z) δ),
      SpinLpLe (X.locMarginal g b β (0+m)) 2
        (D.eval (X.per (0+m)) m x-D.eval (X.per (0+m)) m y)
        (2*A*spinNoise (b (0+m))^3+K*δ) := by
  obtain ⟨K,hK,H⟩ := common_companion_bound n hn R hR
  refine ⟨K,hK,?_⟩
  intro g b B C β M A c δ m X D hmom hA hc hδ _ x y hxy hx hy hrx hry hd
  let o := ancestor g 0 x m
  let S := spinWindow o (spinRadius 1 (b (0+m)))
  let z : S := ⟨o,spinWindow_centre _ _⟩
  let T := X.per (0+m)
  let μ := X.locMarginal (n := n) g b β (0+m)
  let Q := fun q : Config (X.Grp (0+m)) n => spinRestrict T S q
  let F := fun x => D.eval T m x
  let G := fun x q => spinLinear 1 (spinSharp z (spinRadius 1 (b (0+m)))
    (predChain g C 0 m x)) (Bg.ambientConfig (Q q))
  have hqx : SpinLpLe μ 2 (F x-G x) (A*spinNoise (b (0+m))^3) :=
    ((hmom m (by omega) x).2.2.1 z rfl).1
  have hqy : SpinLpLe μ 2 (F y-G y) (A*spinNoise (b (0+m))^3) := by
    exact common_remainder_site D hmom o y hxy.symm z rfl
  have hQ : StronglyMeasurable Q :=
    (Measurable.of_eval fun _ => measurable_pi_apply _).stronglyMeasurable
  have hdiff := H z (spinRadius 1 (b (0+m))) c δ hc hδ μ Q hQ _
    _ hx hy hrx (by change StarLe c (ancestor g 0 x m) _ _; rw [hxy]; exact hry) hd
  change SpinLpLe μ 2 (G x-G y) (K*δ) at hdiff
  have hg : 0 ≤ spinNoise (b (0+m)) := by unfold spinNoise; positivity
  have hh := ((hqx.sub (by norm_num) hqy (by positivity) (by positivity)).add
    (by norm_num) hdiff (by positivity) (by positivity))
  have he : F x-F y = (F x-G x)-(F y-G y)+(G x-G y) := by abel
  rw [he]
  exact hh.mono (by ring_nf; exact le_rfl)

end

end SigmaModel.SpinAccumulation





