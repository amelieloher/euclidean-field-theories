module

public import SigmaModel.Proofs.Pin.RotationSource.Readout
public import SigmaModel.Proofs.Pin.RotationSource.LocalTaylor
public import SigmaModel.Proofs.Pin.RotationSource.Spatial
public import SigmaModel.Proofs.Lift.Velocity.Box

/-! Polynomial models of the local multipliers at a pole, L4413–L4428. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open MvPolynomial LiftSource

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev Arg := D.InputCoord ⊕ D.OutputCoord

abbrev Poly := MvPolynomial (Arg D) ℝ

def args (p : D.CommonCoords) : Arg D → ℝ := Sum.elim p.2 p.1

def argSite : Arg D → Fine D ⊕ Coarse D :=
  Sum.elim (fun i => Sum.inl i.1) (fun i => Sum.inr i.1)

def selectFine (x : Fine D) : Fin n ⊕ Fin n → Arg D :=
  Sum.elim (fun j => Sum.inr (D.chart.parent x,j)) (fun j => Sum.inl (x,j))

def selectCoarse (Y : Coarse D) : Fin n ⊕ Fin n → Arg D :=
  fun k => Sum.inr (Y, k.elim id id)

def localConst (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n) : ℝ :=
  F (e,0,0)

def localLin (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n)
    (sel : Fin n ⊕ Fin n → Arg D) : Poly D :=
  localLinear (localScalar F e) sel

/-- Uniform bounds of the degree and weighted norm, and of the value error of
one local multiplier. -/
theorem local_model (F : Amb n × (Amb n × Amb n) → ℝ) (e : Sph n)
    (M : ℝ) (hM : 1 ≤ M)
    (hf : ∀ u v : Amb n, ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1/2 → LiftFlatScore.JetAt 2 F (e,u,v) M)
    (sel : Fin n ⊕ Fin n → Arg D) :
    let B := M * (n + 1 : ℝ)^2
    |localConst F e| ≤ B ∧ (localLin D F e sel).totalDegree ≤ 1 ∧
    (∀ w : Arg D → ℝ, (∀ i, 0 ≤ w i) →
      liftPolyNorm w (localLin D F e sel) ≤ B * ∑ k, w (sel k)) ∧
    ∀ (g R : ℝ), 0 ≤ g → 1 ≤ R → g * R ≤ (2 * (n + 1 : ℝ))⁻¹ →
      ∀ p : D.CommonCoords, ‖p‖ ≤ R →
        |localScalar F e (g • (args D p ∘ sel)) -
          (localConst F e + g * D.evalCommon (localLin D F e sel) p)| ≤ B * g ^ 2 * R ^ 2 := by
  intro B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hz : (0 : ℝ) ≤ (2 * (n + 1 : ℝ))⁻¹ := by positivity
  have hjet := localScalar_jet F e M hM hf 0 (by simpa using hz)
  have h0 : localScalar F e 0 = localConst F e := by
    rw [localScalar_eq]
    rfl
  refine ⟨?_, localLinear_degree _ _, fun w hw => ?_, ?_⟩
  · have hh := hjet.norm_le 0 (by decide)
    simpa [h0, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hh
  · exact localLinear_norm _ _ w hw _ (by
      simpa only [norm_iteratedFDeriv_one] using hjet.norm_le 1 (by decide))
  · intro g R hg hR hs p hp
    have hcoord (k : Fin n ⊕ Fin n) : |args D p (sel k)| ≤ R := by
      cases h : sel k with
      | inl i =>
        exact (norm_le_pi_norm p.2 i).trans ((le_max_right _ _).trans hp)
      | inr i =>
        exact (norm_le_pi_norm p.1 i).trans ((le_max_left _ _).trans hp)
    have hh := local_taylor hB hg hR hz hs (fun z hz' => by
      have hj := localScalar_jet F e M hM hf z hz'
      exact ⟨hj.smooth, hj.norm_le 2 le_rfl⟩)
      sel (args D p) hcoord
    rw [h0, ← sub_add_eq_sub_sub] at hh
    exact hh

/-- The selected local variables at a fine site are at that site and its parent. -/
theorem selectFine_dist {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (x : Fine D) (k : Fin n ⊕ Fin n) :
    stepDist D (argSite D (selectFine D x k)) (Sum.inl x) ≤ L := by
  cases k with
  | inl j =>
    change sourceDist (liftAux L D.strength) D.grid 0
      (Sum.inr (D.chart.parent x)) (Sum.inl x) ≤ L
    rw [sourceDist_symm (liftAux L D.strength) D.grid 0]
    have h := sourceDist_parent (liftAux L D.strength) D.grid 0 hr.lawful
      (compatible D hg) x
    have hside : D.grid.side = L := by rw [hg]; rfl
    rw [hside] at h
    exact h
  | inr j =>
    change stepDist D (Sum.inl x) (Sum.inl x) ≤ L
    exact (sourceDist_self _ _ _ _).le.trans (Nat.cast_nonneg L)

/-- Weights on scalar arguments using the established doubled-place distance. -/
def weight (a : ℝ) (s : Fine D ⊕ Coarse D) (i : Arg D) : ℝ :=
  Real.exp (a * stepDist D (argSite D i) s)

theorem weight_eq {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (a : ℝ) (Y : Coarse D) :
    weight D a (Sum.inr Y) = D.polyWeight a Y := by
  funext i
  cases i with
  | inl j =>
    change Real.exp (a * sourceDist (liftAux L D.strength) D.grid 0
      (Sum.inl j.1) (Sum.inr Y)) = _
    rw [sourceDist_mixed _ _ _ (compatible D hg)]
    rfl
  | inr j =>
    change Real.exp (a * sourceDist (liftAux L D.strength) D.grid 0
      (Sum.inr j.1) (Sum.inr Y)) = _
    rw [sourceDist_coarse _ _ _ hr.lawful (compatible D hg)]
    have hside : D.grid.side = L := by rw [hg]; rfl
    rw [hside]
    change Real.exp (a * (L * ((liftAux L D.strength).per 1).dist j.1 Y)) =
      Real.exp (a * L * ((liftAux L D.strength).per 1).dist j.1 Y)
    rw [mul_assoc]

theorem weight_mono {a b : ℝ} (hab : a ≤ b) (s : Fine D ⊕ Coarse D) (i : Arg D) :
    weight D a s i ≤ weight D b s i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (sourceDist_nonneg _ _ _ _ _))

theorem weight_one {a : ℝ} (ha : 0 ≤ a) (s : Fine D ⊕ Coarse D) (i : Arg D) :
    1 ≤ weight D a s i :=
  Real.one_le_exp (mul_nonneg ha (sourceDist_nonneg _ _ _ _ _))

theorem selectFine_weight {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (a : ℝ) (ha : 0 ≤ a) (s : Fine D ⊕ Coarse D)
    (x : Fine D) (k : Fin n ⊕ Fin n) :
    weight D a s (selectFine D x k) ≤ Real.exp (a * L) *
      Real.exp (a * stepDist D (Sum.inl x) s) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht := sourceDist_triangle (liftAux L D.strength) D.grid 0
    (argSite D (selectFine D x k)) (Sum.inl x) s
  have hx := selectFine_dist D hg hr x k
  exact (mul_le_mul_of_nonneg_left ht ha).trans (by
    rw [mul_add]
    gcongr)

end

end SigmaModel.PinRotationSource
