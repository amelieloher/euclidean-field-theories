module

public import SigmaModel.Statements.Exp.Local
public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals

/-!
# Gaussian marginal comparison for RegionFree (L1505)

The Gaussian integral of a function reading a finite set of coordinates depends only on
the covariance restricted to those coordinates.
-/

public section

namespace SigmaModel.ExpRegion

open MeasureTheory Bg
open scoped Matrix

/-- Integrals of measurable functions which inspect identical Gaussian marginals agree. -/
theorem gaussian_integral_eq {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {𝕜 : Type} [RCLike 𝕜]
    (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (i : K → I) (j : K → J) (hCov : P.submatrix i i = Q.submatrix j j)
    (f : (I → ℝ) → 𝕜) (g : (J → ℝ) → 𝕜) (F : (K → ℝ) → 𝕜)
    (hF : Measurable F)
    (hf : ∀ z, f z = F (z ∘ i)) (hg : ∀ z, g z = F (z ∘ j)) :
    (∫ z, f z ∂gaussianCoords 0 P) = ∫ z, g z ∂gaussianCoords 0 Q := by
  have hi : Measurable (fun z : I → ℝ => z ∘ i) :=
    Measurable.of_eval fun a => measurable_pi_apply (i a)
  have hj : Measurable (fun z : J → ℝ => z ∘ j) :=
    Measurable.of_eval fun a => measurable_pi_apply (j a)
  have h₁ := SpinContraction.centered_gaussian_marginal i P hP
  have h₂ := SpinContraction.centered_gaussian_marginal j Q hQ
  change (gaussianCoords 0 P).map (fun z => z ∘ i) = _ at h₁
  change (gaussianCoords 0 Q).map (fun z => z ∘ j) = _ at h₂
  calc
    (∫ z, f z ∂gaussianCoords 0 P) =
        ∫ z, F z ∂(gaussianCoords 0 P).map (fun z => z ∘ i) := by
      rw [integral_map hi.aemeasurable hF.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall hf)
    _ = ∫ z, F z ∂(gaussianCoords 0 Q).map (fun z => z ∘ j) := by rw [h₁, h₂, hCov]
    _ = ∫ z, g z ∂gaussianCoords 0 Q := by
      rw [integral_map hj.aemeasurable hF.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hg z).symm)

section Samples

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The sample at a read site depends on its fixed spin or its own Gaussian coordinates. -/
theorem sample_eq_at (B S : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
    (ηB : Config (X.fixed B m) n) (ηS : Config (X.fixed S m) n)
    (ZB : X.free B m × Fin n → ℝ) (ZS : X.free S m × Fin n → ℝ)
    (hFixed : X.withFixed B m V ηB = X.withFixed S m V ηS)
    (x : G) (hFree : x ∈ X.free B m ↔ x ∈ X.free S m)
    (hMean : ∀ q, X.mu ⟨B,m,V,q⟩ x = X.mu ⟨S,m,V,q⟩ x)
    (hCoord : ∀ (hb : x ∈ X.free B m) (hs : x ∈ X.free S m) i,
      ZB (⟨x,hb⟩,i) = ZS (⟨x,hs⟩,i)) :
    X.sample B m V ηB ZB x = X.sample S m V ηS ZS x := by
  classical
  by_cases hb : x ∈ X.free B m
  · have hs := hFree.mp hb
    simp only [StepOn.sample, dite_eq_left hb, dite_eq_left hs, tangentSample]
    rw [hFixed, hMean]
    congr 4
    apply congrArg (WithLp.toLp 2)
    funext i
    exact hCoord hb hs i
  · have hs : x ∉ X.free S m := fun h => hb (hFree.mpr h)
    simp only [StepOn.sample, dite_eq_right hb, dite_eq_right hs, hFixed]

/-- The fixed configuration is preserved by transport along equality of the fixed sets. -/
theorem withFixed_transport (B S : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) (h : X.fixed B m = X.fixed S m)
    (η : Config (X.fixed S m) n) :
    X.withFixed B m V (fun x => η ⟨x.val,h ▸ x.property⟩) =
      X.withFixed S m V η := by
  classical
  funext x
  by_cases hb : x ∈ X.fixed B m
  · have hs : x ∈ X.fixed S m := h ▸ hb
    simp only [StepOn.withFixed, dite_eq_left hb, dite_eq_left hs]
  · have hs : x ∉ X.fixed S m := fun hs => hb (h.symm ▸ hs)
    simp only [StepOn.withFixed, dite_eq_right hb, dite_eq_right hs]

/-- Integrals agree when the two regional integrands read only the common marginal. -/
theorem sampled_integral_eq (B S U : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (A : G' → Option Lattice)
    (hFixed : X.fixed B (StepOn.patternOf C) = X.fixed S (StepOn.patternOf C))
    (hP : (X.matC B (StepOn.patternOf C)).PosSemidef)
    (hQ : (X.matC S (StepOn.patternOf C)).PosSemidef)
    (hRegion : ∀ x ∈ X.sites U,
      (x ∈ X.free B (StepOn.patternOf C) ↔ x ∈ X.free S (StepOn.patternOf C)) ∧
      ∀ q, X.mu ⟨B,StepOn.patternOf C,V,q⟩ x =
        X.mu ⟨S,StepOn.patternOf C,V,q⟩ x)
    (hCov : ∀ x ∈ X.sites U, ∀ y ∈ X.sites U,
      X.covK B (StepOn.patternOf C) x y = X.covK S (StepOn.patternOf C) x y)
    (hRead : ∀ q q', (∀ x ∈ X.sites U, q x = q' x) →
      X.integrand B C V A q = X.integrand S C V A q')
    (hMeas : ∀ η : Config (X.fixed S (StepOn.patternOf C)) n, Measurable
      (fun Z => X.integrand S C V A (X.sample S (StepOn.patternOf C) V η Z)))
    (η : Config (X.fixed S (StepOn.patternOf C)) n) :
    (∫ Z, X.integrand B C V A (X.sample B (StepOn.patternOf C) V
      (fun x => η ⟨x.val,hFixed ▸ x.property⟩) Z)
      ∂X.noise n B (StepOn.patternOf C)) =
    ∫ Z, X.integrand S C V A (X.sample S (StepOn.patternOf C) V η Z)
      ∂X.noise n S (StepOn.patternOf C) := by
  classical
  let m := StepOn.patternOf C
  let E := X.free S m ∩ X.sites U
  let i : E × Fin n → X.free B m × Fin n := fun p =>
    (⟨p.1, (hRegion p.1 (Finset.mem_inter.mp p.1.property).2).1.mpr
      (Finset.mem_inter.mp p.1.property).1⟩, p.2)
  let j : E × Fin n → X.free S m × Fin n := fun p =>
    (⟨p.1,(Finset.mem_inter.mp p.1.property).1⟩,p.2)
  let extend (Z : E × Fin n → ℝ) (p : X.free S m × Fin n) : ℝ :=
    if h : p.1.val ∈ E then Z (⟨p.1.val,h⟩,p.2) else 0
  have hj (Z : E × Fin n → ℝ) (p : E × Fin n) : extend Z (j p) = Z p := by
    simp [extend,j,p.1.property]
  let F (Z : E × Fin n → ℝ) := X.integrand S C V A (X.sample S m V η (extend Z))
  have hext : Measurable extend := by
    apply Measurable.of_eval
    intro p
    by_cases h : p.1.val ∈ E
    · let k : E × Fin n := (⟨p.1.val,h⟩,p.2)
      simpa only [extend,dite_eq_left h,k] using
        (measurable_pi_apply k : Measurable (fun Z : E × Fin n → ℝ => Z k))
    · simp only [extend,dite_eq_right h]
      exact measurable_const
  have hF : Measurable F := (hMeas η).comp hext
  have hfs : X.withFixed B m V (fun x => η ⟨x.val,hFixed ▸ x.property⟩) =
      X.withFixed S m V η := withFixed_transport X B S m V hFixed η
  have hf (Z : X.free B m × Fin n → ℝ) :
      X.integrand B C V A (X.sample B m V (fun x => η ⟨x.val,hFixed ▸ x.property⟩) Z) =
        F (Z ∘ i) := by
    apply hRead
    intro x hx
    apply sample_eq_at X B S m V _ _ _ _ hfs x (hRegion x hx).1 (hRegion x hx).2
    intro hb hs k
    let p : E × Fin n := (⟨x,Finset.mem_inter.mpr ⟨hs,hx⟩⟩,k)
    exact (hj (Z ∘ i) p).symm
  have hg (Z : X.free S m × Fin n → ℝ) :
      X.integrand S C V A (X.sample S m V η Z) = F (Z ∘ j) := by
    calc
      _ = X.integrand B C V A (X.sample S m V η Z) :=
        (hRead _ _ fun _ _ => rfl).symm
      _ = _ := by
        apply hRead
        intro x hx
        apply sample_eq_at X S S m V _ _ _ _ rfl x Iff.rfl (fun _ => rfl)
        intro hb hs k
        let p : E × Fin n := (⟨x,Finset.mem_inter.mpr ⟨hs,hx⟩⟩,k)
        exact (hj (Z ∘ j) p).symm
  unfold StepOn.noise
  apply gaussian_integral_eq _ _ (hP.kronecker Matrix.PosSemidef.one)
    (hQ.kronecker Matrix.PosSemidef.one) i j _ _ _ F hF hf hg
  ext p q
  change X.covK B m p.1 q.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2 =
    X.covK S m p.1 q.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2 q.2
  rw [hCov p.1 (Finset.mem_inter.mp p.1.property).2
    q.1 (Finset.mem_inter.mp q.1.property).2]

end Samples

end SigmaModel.ExpRegion
