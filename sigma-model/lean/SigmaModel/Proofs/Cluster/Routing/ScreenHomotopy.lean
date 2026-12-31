module

public import SigmaModel.Proofs.Cluster.Routing.RelativeArc
public import SigmaModel.Proofs.Cluster.Routing.ArcSupport
public import SigmaModel.Proofs.Cluster.Routing.SpinVelocity
public import SigmaModel.Proofs.Bg.Complex.Basic.McShane

/-!
# ScreenHomotopy
The label change of L6153 and the rotation and skew velocity of L6155.
-/

public section

namespace SigmaModel

namespace ScreenRouting

open Bg.PathGeometry

variable {a b t w S : ℕ}

private theorem path_variation {X : Type*} (f : X → ℝ) (C : ℝ) (m : ℕ)
    (p : Fin (m + 1) → X) (h : ∀ j : Fin m, |f (p j.castSucc) - f (p j.succ)| ≤ C) :
    |f (p 0) - f (p (Fin.last m))| ≤ (m : ℝ) * C := by
  induction m with
  | zero => simp
  | succ m ih =>
    let q (j : Fin (m + 1)) := p j.castSucc
    have hq (j : Fin m) : |f (q j.castSucc) - f (q j.succ)| ≤ C :=
      h j.castSucc
    have h₁ := ih q hq
    have h₂ := h (Fin.last m)
    have h₃ := abs_sub_le (f (p 0)) (f (q (Fin.last m))) (f (p (Fin.last (m + 1))))
    change |f (p 0) - f (p (Fin.last m).castSucc)| ≤ _ at h₁
    change |f (p (Fin.last m).castSucc) - f (p (Fin.last (m + 1)))| ≤ _ at h₂
    change |f (p 0) - f (p (Fin.last (m + 1)))| ≤
      |f (p 0) - f (p (Fin.last m).castSucc)| +
        |f (p (Fin.last m).castSucc) - f (p (Fin.last (m + 1)))| at h₃
    rw [Nat.cast_succ, add_mul, one_mul]
    exact h₃.trans (add_le_add h₁ h₂)

private noncomputable def bondConstant : ℝ := 7 * arcRate * (8 * Real.pi)
private noncomputable def extensionConstant : ℝ := 2 * bondConstant + 4 * arcRate

private theorem bondConstant_nonneg : 0 ≤ bondConstant :=
  mul_nonneg (mul_nonneg (by norm_num) arcRate_pos.le) (mul_nonneg (by norm_num) Real.pi_pos.le)

private theorem extensionConstant_pos : 0 < extensionConstant :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) bondConstant_nonneg)
    (mul_pos (by norm_num) arcRate_pos)

private noncomputable def prescribedVelocity (o : Site t w) (S : ℕ)
    (old new : ScreenLabels (Site a b)) (τ : ℝ) (x : Site t w) (i : Fin 3) : ℝ :=
  velocityCoeff (contractionVelocity (screenRelativeArc o S old new x) τ) i

private theorem grid_variation [NeZero t] [NeZero w] (hT : ScreeningTorus a b S t w)
    (o : Site t w) (old new : ScreenLabels (Site a b)) (τ : ℝ) (i : Fin 3)
    (x y : Site t w) (hx : x ∈ screenGrid o S Finset.univ) (hy : y ∈ screenGrid o S Finset.univ) :
    |prescribedVelocity o S old new τ x i - prescribedVelocity o S old new τ y i| ≤
      2 * bondConstant / S * siteDist x y := by
  obtain ⟨m, p, hm, h₀, h₁, hG, hb⟩ := ScreenGridRouting.proof a b t w S hT o x hx y hy
  let f (z : Site t w) := prescribedVelocity o S old new τ z i
  have hs : 0 ≤ bondConstant / (S : ℝ) := div_nonneg bondConstant_nonneg (Nat.cast_nonneg _)
  have hb' (j : Fin m) : |f (p j.castSucc) - f (p j.succ)| ≤ bondConstant / S := by
    have hp := relative_bond hT.1 hT.2.2.2.1 hT.2.2.2.2 o old new
      (grid_mem.mp (hG j.castSucc)) (grid_mem.mp (hG j.succ)) (hb j)
    obtain ⟨θ, hθ⟩ := relative_axis o S old new (p j.castSucc)
    obtain ⟨φ, hφ⟩ := relative_axis o S old new (p j.succ)
    unfold f prescribedVelocity
    rw [hθ, hφ] at hp ⊢
    refine (velocityCoeff_sub_le _ _ _).trans
      ((contractionVelocity_variation θ φ τ).trans ?_)
    calc
      _ ≤ (7 * arcRate) * (8 * Real.pi / S) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) arcRate_pos.le)
      _ = _ := by simp only [bondConstant, mul_div_assoc]
  have hh := path_variation f (bondConstant / S) m p hb'
  rw [h₀, h₁] at hh
  have hm' : (m : ℝ) ≤ 2 * (siteDist x y : ℝ) := by exact_mod_cast hm
  exact hh.trans ((mul_le_mul_of_nonneg_right hm' hs).trans_eq (by ring))

private theorem boundary_variation [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hT : ScreeningTorus a b S t w) (o : Site t w) (v : Site a b)
    (old new : ScreenLabels (Site a b)) (h : screenAgreesOff (screenUnitBall v) old new)
    (τ : ℝ) (i : Fin 3) (x y : Site t w)
    (hy : y ∈ screenInnerBoundary (screenBox S (screenVertex o S v))) :
    |prescribedVelocity o S old new τ x i - prescribedVelocity o S old new τ y i| ≤
      extensionConstant / S * siteDist x y := by
  let z := screenVertex o S v
  have hy' : 3 * S < siteMaxDist y z := boundary_far hT.1 hy
  have hz : 2 * S < siteMaxDist y z := by omega
  have hy₀ := relative_eq_one_of_far hT o y v old new h hz
  unfold prescribedVelocity
  rw [hy₀, contractionVelocity_self]
  by_cases hx : 2 * S < siteMaxDist x z
  · rw [relative_eq_one_of_far hT o x v old new h hx, contractionVelocity_self, sub_self, abs_zero]
    exact mul_nonneg (div_nonneg extensionConstant_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · have hdist := maxDist_triangle y x z
    have hle := maxDist_le_dist y x
    rw [dist_comm y x] at hle
    have hs : S ≤ siteDist x y := by omega
    have hs' : (S : ℝ) ≤ (siteDist x y : ℝ) := by exact_mod_cast hs
    have hS : (0 : ℝ) < S := by exact_mod_cast hT.1
    obtain ⟨θ, hθ⟩ := relative_axis o S old new x
    rw [hθ]
    refine (velocityCoeff_sub_le _ _ _).trans ?_
    rw [sub_zero]
    refine (contractionVelocity_bound θ τ).trans ?_
    calc
      _ ≤ extensionConstant := by
        unfold extensionConstant
        linarith [bondConstant_nonneg]
      _ = extensionConstant / (S : ℝ) * S := (div_mul_cancel₀ _ hS.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs' (div_nonneg extensionConstant_pos.le hS.le)

private theorem extend_velocity [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hT : ScreeningTorus a b S t w) (o : Site t w) (v : Site a b)
    (old new : ScreenLabels (Site a b)) (h : screenAgreesOff (screenUnitBall v) old new)
    (τ : ℝ) (i : Fin 3) :
    let X := screenBox S (screenVertex o S v)
    let G := screenGrid o S Finset.univ
    ∃ g : Site t w → ℝ,
      (∀ x ∈ G, g x = prescribedVelocity o S old new τ x i) ∧
      (∀ x ∈ screenInnerBoundary X, g x = 0) ∧
      ∀ x y, |g x - g y| ≤ extensionConstant / S * siteDist x y := by
  dsimp only
  let X := screenBox S (screenVertex o S v)
  let G := screenGrid o S Finset.univ
  let f (x : Site t w) := prescribedVelocity o S old new τ x i
  have hL := div_nonneg extensionConstant_pos.le (Nat.cast_nonneg S)
  have hLip : ∀ x ∈ (↑G : Set (Site t w)) ∪ screenInnerBoundary X,
      ∀ y ∈ (↑G : Set (Site t w)) ∪ screenInnerBoundary X,
        |f x - f y| ≤ extensionConstant / S * siteDist x y := by
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine (grid_variation hT o old new τ i x y hx hy).trans
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg S)
      unfold extensionConstant
      linarith [arcRate_pos]
    · exact boundary_variation hT o v old new h τ i x y hy
    · rw [abs_sub_comm, dist_comm]
      exact boundary_variation hT o v old new h τ i y x hx
    · exact boundary_variation hT o v old new h τ i x y hy
  let ρ (x y : Site t w) := (siteDist x y : ℝ)
  have hdiag (x : Site t w) : ρ x x = 0 := by simp [ρ, siteDist]
  have hsym (x y : Site t w) : ρ x y = ρ y x := by simp [ρ, dist_comm]
  have htri (x y z : Site t w) : ρ x z ≤ ρ x y + ρ y z := by
    dsimp [ρ]
    exact_mod_cast dist_triangle x y z
  obtain ⟨g, hg, hg'⟩ := Bg.McShane.proof ρ hdiag hsym htri
    ((↑G : Set (Site t w)) ∪ screenInnerBoundary X) f _ hL hLip
  refine ⟨g, fun x hx => hg x (Or.inl hx), ?_, hg'⟩
  intro x hx
  rw [hg x (Or.inr hx)]
  have hfar := boundary_far hT.1 hx
  have hfar' : 2 * S < siteMaxDist x (screenVertex o S v) := by omega
  simp [f, prescribedVelocity, relative_eq_one_of_far hT o x v old new h hfar',
    contractionVelocity_self, velocityCoeff_zero]

private theorem homotopy : ScreenHomotopy.Stmt := by
  refine ⟨12 * extensionConstant, mul_pos (by norm_num) extensionConstant_pos, ?_⟩
  intro n a b t w S _ _ _ _ hn hT o v old new h
  dsimp only
  let X := screenBox S (screenVertex o S v)
  let G := screenGrid o S Finset.univ
  classical
  choose θ hθ using relative_axis o S old new
  let R (τ : ℝ) (x : Site t w) :=
    if x ∈ G then contractRotation hn (screenAxisArc (θ x)) (contract_norm (θ x)) τ
    else LinearIsometryEquiv.refl ℝ (Amb n)
  choose g hgG hgB hgLip using extend_velocity hT o v old new h
  let B (τ : ℝ) (x : Site t w) := spinVelocity hn (fun i => g τ i x)
  have hApp (τ : ℝ) (x : Site t w) (hx : x ∈ G) (q : Amb n) :
      R τ x q = Bg.quaternionSpin hn (screenContractArc τ (screenRelativeArc o S old new x)) q := by
    simp only [R, ite_eq_left hx, contractRotation_apply, hθ x]
  refine ⟨R, B, ?_, ?_, hApp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ G
    · apply LinearIsometryEquiv.ext
      intro q
      rw [hApp 0 x hx, contract_zero, quaternionSpin_one]
      rfl
    · simp [R, hx]
  · intro τ x hx
    rcases hx with hx | hx
    · change x ∉ G at hx
      simp [R, hx]
    · by_cases hG : x ∈ G
      · apply LinearIsometryEquiv.ext
        intro q
        rw [hApp τ x hG, relative_eq_one_of_far hT o x v old new h hx,
          contract_self, quaternionSpin_one]
        rfl
      · simp [R, hG]
  · intro x hx q
    rw [hApp 1 x hx, contract_one]
  · intro x
    by_cases hx : x ∈ G
    · simpa only [R, ite_eq_left hx] using
        (contractRotation_smooth hn (screenAxisArc (θ x)) (contract_norm (θ x)))
    · simp only [R, ite_eq_right hx]
      exact contDiff_const
  · intro τ _ x hx
    have hG : x ∈ G := by
      apply grid_mem.mpr
      exact (Finset.mem_filter.mp hx).2
    simp only [R, ite_eq_left hG]
    rw [contractRotation_deriv]
    congr 1
    congr 1
    funext i
    rw [hgG τ i x hG]
    simp only [prescribedVelocity, hθ x]
  · intro τ x _
    exact spinVelocity_skew hn _
  · intro τ x hx
    have hh : (fun i => g τ i x) = (0 : Fin 3 → ℝ) := funext fun i => hgB τ i x hx
    simp only [B, hh, spinVelocity_zero]
  · intro τ _ x _ y _
    exact (spinVelocity_sub_bound hn _ _ _ (fun i => hgLip τ i x y)).trans_eq (by ring)

end ScreenRouting

theorem ScreenHomotopy.proof : ScreenHomotopy.Stmt := ScreenRouting.homotopy

end SigmaModel
