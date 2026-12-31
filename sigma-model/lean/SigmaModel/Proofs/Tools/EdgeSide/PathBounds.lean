module

public import SigmaModel.Proofs.Obs.EdgeMap.CoarsePaths
public import SigmaModel.Proofs.Obs.EdgeMap.Correction
public import SigmaModel.Proofs.Obs.EdgeMap.Convolution

/-! Localized path sums, curl and right multiplication in L975–L980 and L6804. -/

public section

namespace SigmaModel.Tools.EdgeSide

open ObsEdgeMap ObsFold

/-- The product of localized weights gives a localized path kernel. -/
theorem path_product_bound {g : StepGrid} (hg : g.IsLawful) {a P G : ℝ}
    (ha : 0 < a) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (χ Γ : Lattice → Lattice → ℝ)
    (hp : ∀ x Y, |χ x Y| ≤ P*Real.exp (-a*(g.centreDist x Y/g.side)))
    (hΓ : ∀ x Y, |Γ x Y| ≤ G*Real.exp (-a*(g.centreDist x Y/g.side)))
    (x : Lattice) (f : EdgeOf Lattice) :
    Summable (fun p : Lattice × Lattice => ‖χ x p.1*Γ x p.2*pathCharge p.1 p.2 f‖) ∧
      |pathSum (fun Z Y => χ x Z*Γ x Y) f| ≤
        P*G*(4/a)*(Real.exp (a/4)*∑' z : Lattice, Real.exp (-(a/4)*euclNorm z))^2*
          Real.exp (-(a/10)*(g.centreDist x f.1/g.side)) := by
  refine pathSum_bound hg ha (mul_nonneg hP hG) x (fun Z Y => χ x Z*Γ x Y) ?_ f
  intro Z Y
  rw [abs_mul]
  refine (mul_le_mul (hp x Z) (hΓ x Y) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_add,Real.exp_add]
  ring

/-- Difference of path products, retaining the full first power of the comparison parameter. -/
theorem path_product_difference {g : StepGrid} (hg : g.IsLawful) {a P G U V t : ℝ}
    (ha : 0 < a) (hP : 0 ≤ P) (hG : 0 ≤ G) (hU : 0 ≤ U) (hV : 0 ≤ V) (ht : 0 ≤ t)
    (χ₁ χ₂ Γ₁ Γ₂ : Lattice → Lattice → ℝ)
    (hp : ∀ i : Bool, ∀ x Y, |(if i then χ₁ else χ₂) x Y| ≤
      P*Real.exp (-a*(g.centreDist x Y/g.side)))
    (hΓ : ∀ i : Bool, ∀ x Y, |(if i then Γ₁ else Γ₂) x Y| ≤
      G*Real.exp (-a*(g.centreDist x Y/g.side)))
    (hpd : ∀ x Y, |χ₁ x Y-χ₂ x Y| ≤ U*t*Real.exp (-a*(g.centreDist x Y/g.side)))
    (hΓd : ∀ x Y, |Γ₁ x Y-Γ₂ x Y| ≤ V*t*Real.exp (-a*(g.centreDist x Y/g.side)))
    (x : Lattice) (f : EdgeOf Lattice) :
    |pathSum (fun Z Y => χ₁ x Z*Γ₁ x Y) f-pathSum (fun Z Y => χ₂ x Z*Γ₂ x Y) f| ≤
      (U*G+P*V)*(4/a)*(Real.exp (a/4)*∑' z : Lattice, Real.exp (-(a/4)*euclNorm z))^2*
        t*Real.exp (-(a/10)*(g.centreDist x f.1/g.side)) := by
  have hp₁ (x Y : Lattice) := hp true x Y
  have hp₂ (x Y : Lattice) := hp false x Y
  have hΓ₁ (x Y : Lattice) := hΓ true x Y
  have hΓ₂ (x Y : Lattice) := hΓ false x Y
  simp only [ite_true, Bool.false_eq_true, ite_false] at hp₁ hp₂ hΓ₁ hΓ₂
  have hs₁ := (path_product_bound hg ha hP hG χ₁ Γ₁ hp₁ hΓ₁ x f).1.of_norm
  have hs₂ := (path_product_bound hg ha hP hG χ₂ Γ₂ hp₂ hΓ₂ x f).1.of_norm
  have hw (Z Y : Lattice) :
      |χ₁ x Z*Γ₁ x Y-χ₂ x Z*Γ₂ x Y| ≤ (U*G+P*V)*t*
        Real.exp (-a*(g.centreDist x Z/g.side+g.centreDist x Y/g.side)) := by
    rw [show χ₁ x Z*Γ₁ x Y-χ₂ x Z*Γ₂ x Y =
      (χ₁ x Z-χ₂ x Z)*Γ₁ x Y+χ₂ x Z*(Γ₁ x Y-Γ₂ x Y) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    refine (add_le_add (mul_le_mul (hpd x Z) (hΓ₁ x Y) (abs_nonneg _) (by positivity))
      (mul_le_mul (hp₂ x Z) (hΓd x Y) (abs_nonneg _) (by positivity))).trans_eq ?_
    rw [mul_add,Real.exp_add]
    ring
  have he : pathSum (fun Z Y => χ₁ x Z*Γ₁ x Y) f-
        pathSum (fun Z Y => χ₂ x Z*Γ₂ x Y) f =
      pathSum (fun Z Y => χ₁ x Z*Γ₁ x Y-χ₂ x Z*Γ₂ x Y) f := by
    unfold pathSum
    simp only [sub_mul,hs₁.tsum_sub hs₂]
  rw [he]
  exact ((pathSum_bound hg ha (show 0 ≤ (U*G+P*V)*t by positivity)
    x _ hw f).2).trans_eq (by ring)

private theorem backward_shift_exp {g : StepGrid} (hg : g.IsLawful) {a : ℝ}
    (ha : 0 ≤ a) (x Y : Lattice) (i : Fin 2) :
    Real.exp (-a*(g.centreDist (x-unitStep i) Y/g.side)) ≤
      Real.exp a*Real.exp (-a*(g.centreDist x Y/g.side)) := by
  have h := fine_triangle hg x (x-unitStep i) Y
  have hi : euclNorm (unitStep i) = 1 := by fin_cases i <;> simp [euclNorm,unitStep]
  rw [show x-(x-unitStep i) = unitStep i by abel, hi] at h
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have h1 : (1:ℝ)/g.side ≤ 1 := div_le_self zero_le_one hs
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left h1 ha])

/-- A curl loses only a constant in an entrywise exponential estimate. -/
theorem curl_bound {g : StepGrid} (hg : g.IsLawful) {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (J : Lattice → EdgeOf Lattice → ℝ)
    (hJ : ∀ x f, |J x f| ≤ M*Real.exp (-a*(g.centreDist x f.1/g.side)))
    (e f : EdgeOf Lattice) :
    |curlAdj J e f| ≤ M*(1+Real.exp a)*Real.exp (-a*(g.centreDist e.1 f.1/g.side)) := by
  unfold curlAdj
  split_ifs
  · refine (abs_sub _ _).trans ((add_le_add (hJ e.1 f) (hJ _ f)).trans ?_)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (backward_shift_exp hg ha e.1 f.1 1) hM)).trans_eq (by ring)
  · refine (abs_sub _ _).trans ((add_le_add (hJ _ f) (hJ e.1 f)).trans ?_)
    exact (add_le_add (mul_le_mul_of_nonneg_left
      (backward_shift_exp hg ha e.1 f.1 0) hM) le_rfl).trans_eq (by ring)

/-- The adjoint curl is linear. -/
theorem curl_sub (J₁ J₂ : Lattice → EdgeOf Lattice → ℝ) (e f : EdgeOf Lattice) :
    curlAdj J₁ e f-curlAdj J₂ e f = curlAdj (fun x f => J₁ x f-J₂ x f) e f := by
  unfold curlAdj
  split_ifs <;> ring

/-- The product difference identity needs only the relevant bounded rows and summable columns. -/
theorem right_product_sub {X Y Z : Type} (K₁ K₂ : X → Y → ℝ) (I₁ I₂ : Y → Z → ℝ)
    (h₁ : ∀ x, ∃ M : ℝ, ∀ y, |K₁ x y| ≤ M)
    (h₂ : ∀ x, ∃ M : ℝ, ∀ y, |K₂ x y| ≤ M)
    (hi₁ : ∀ z, Summable (fun y => ‖I₁ y z‖))
    (hi₂ : ∀ z, Summable (fun y => ‖I₂ y z‖)) (x : X) (z : Z) :
    kerMul K₁ I₁ x z-kerMul K₂ I₂ x z =
      kerMul (fun x y => K₁ x y-K₂ x y) I₁ x z+
      kerMul K₂ (fun y z => I₁ y z-I₂ y z) x z := by
  have hs (K : X → Y → ℝ) (I : Y → Z → ℝ)
      (hK : ∀ x, ∃ M : ℝ, ∀ y, |K x y| ≤ M)
      (hI : ∀ z, Summable (fun y => ‖I y z‖)) :
      Summable (fun y => K x y*I y z) := by
    obtain ⟨M,hM⟩ := hK x
    apply Summable.of_norm_bounded ((hI z).mul_left M)
    intro y
    rw [norm_mul,Real.norm_eq_abs (K x y)]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  have h₁₁ := hs K₁ I₁ h₁ hi₁
  have h₂₁ := hs K₂ I₁ h₂ hi₁
  have h₂₂ := hs K₂ I₂ h₂ hi₂
  simp only [kerMul,sub_mul,mul_sub,h₁₁.tsum_sub h₂₁,h₂₁.tsum_sub h₂₂]
  ring

end SigmaModel.Tools.EdgeSide
