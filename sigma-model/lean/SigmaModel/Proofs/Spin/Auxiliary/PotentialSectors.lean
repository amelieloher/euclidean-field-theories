module

public import SigmaModel.Proofs.Spin.Auxiliary.PotentialIdentity
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialPoly
import SigmaModel.Proofs.Spin.Auxiliary.PotentialArea
import SigmaModel.Proofs.Spin.Auxiliary.PotentialScales
import SigmaModel.Proofs.Spin.Auxiliary.PotentialRemainder
import SigmaModel.Proofs.Spin.Auxiliary.PotentialBudget

/-! The five sector estimates for `SpinAuxPotentialBound.Stmt`, L3326. -/

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace SigmaModel.SpinAuxPotential

open LiftFlatScore LiftFlat

noncomputable section

abbrev JointCoords (X : TorusChain) (n : ℕ) :=
  (X.Grp 0 × Fin n → ℝ) × (X.Grp 1 × Fin n → ℝ)

open Classical in
/-- The five contributions to the potential after its output-only term is removed. -/
def sectorSum {n : ℕ} (X : TorusChain) (grid : StepGrid) (e : Sph n)
    (b σ : ℝ) (κ : Lattice → ℝ) (R : StepRules) (i : ℕ)
    (f : (spinActionPatch σ 0 → Amb n) → ℝ) (p : JointCoords X n) : ℝ :=
  let g := spinNoise b
  let S := 2 * σ ^ 20
  let τ := 2 * g * σ ^ 20
  let T := X.per 0
  let K := foldKernel T.lift T.proj (convKer κ)
  let u := fun x => clipCoord e (σ ^ 20) x p.1
  let v := fun y => outputClip e σ p.2 y
  let q := spinChartReadAmbient e g σ p.1
  let AK := spinActionFold T (fun x q =>
      b / 2 * ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z *
        inner ℝ (q x : Amb n) (q (x + z))) q -
      S ^ 2 / 2 * (∑ x, ∑ y, K x y * inner ℝ (u x) (u y))
  let AP := ∑ o : X.Grp 0, localPolynomial (R.poly i) R.sym σ b
    (toPlane (T.lift o)) (fun y => q (T.proj (toLattice y)))
  let AR := spinActionFold T (spinActionTranslate f) q
  let AC := (b * τ ^ 4) * (∑ y, transitionBlockError X grid e (τ ^ 2) u v y)
  let AJ := (∑ x, Real.log (1 - τ ^ 2 * ‖u x‖ ^ 2)) / 2
  AK + AP + AR + AC + AJ

/-- Uniform sector bound for arbitrary finite tori satisfying the size bound. -/
theorem sector_jets (n : ℕ) (grid : StepGrid) (Agrid : ℕ → ℝ) (F : FormClass)
    (hgrid : grid.IsRegular Agrid) (σpoly : ℕ → ℕ → ℝ) (C_L K₁ M : ℝ) (h : ℕ)
    (hCL : 0 < C_L) (hK₁ : 0 < K₁) (hM : 1 ≤ M) :
    ∃ K b₀ : ℝ, ∃ d : ℕ, 0 < K ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
        (2 * spinNoise b * σ ^ 20 ≤ 1 / 64) ∧ 1 ≤ σ ∧
        ∀ X : TorusChain,
          (Fintype.card (X.Grp 0) : ℝ) ≤ M * σ ^ 20 →
          (Fintype.card (X.Grp 1) : ℝ) ≤ M * σ ^ 20 →
        ∀ (κ : Lattice → ℝ), IsForm F κ →
        ∀ (R : StepRules) (i : ℕ), CoefBound (R.poly i) σpoly C_L →
        ∀ (f : (spinActionPatch σ 0 → Amb n) → ℝ),
          ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f →
          (∀ (w : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
            w.IsUnit → w.length ≤ 6 →
              spinNoise b ^ w.length * |Bg.rotWord w f (Bg.ambientConfig q)| ≤
                K₁ * spinNoise b ^ 6 * σ ^ h) →
        ∀ (e : Sph n) (p : JointCoords X n),
          JetAt 4 (sectorSum X grid e b σ κ R i f) p (K * spinNoise b ^ 2 * σ ^ d) := by
  classical
  obtain ⟨A, hA, hClip⟩ := joint_clip_jet n
  obtain ⟨cTail, CK, hcTail, hCK, hKinetic⟩ := kinetic_fold_jet n A hA F
  obtain ⟨CP, hCP, hPoly⟩ := poly_fold_jet n A hA
  obtain ⟨CR, hCR, hRemainder⟩ := remainder_fold n A hA
  obtain ⟨CC, hCC, hCost⟩ := blockError_comp_jet (n := n) hgrid
  obtain ⟨CJ, hCJ, hArea⟩ := area_jet n
  obtain ⟨b₀, hb₀, hsmall⟩ := small_chart cTail hcTail
  let B := M ^ 2 * CK * 16 + M * CP * C_L * 64 + M * CR * K₁ +
    M * (24 * CC * A ^ 4) * 16 + M * (24 * CJ * A ^ 4) * 4
  let d := h + 148
  have hA₀ := zero_le_one.trans hA
  have hM₀ := zero_le_one.trans hM
  have hCK₀ := zero_le_one.trans hCK
  have hCP₀ := zero_le_one.trans hCP
  have hCR₀ := zero_le_one.trans hCR
  have hCC₀ := zero_le_one.trans hCC
  have hCJ₀ := zero_le_one.trans hCJ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1 + B, b₀, d, by positivity, hb₀, ?_⟩
  intro b σ hb hσ₁ hσ₂
  have hb₁ : 1 ≤ b := hb₀.le.trans hb
  have hbpos : 0 < b := zero_lt_one.trans_le hb₁
  obtain ⟨hσ, hτ, htail⟩ := hsmall b σ hb hσ₁ hσ₂
  refine ⟨hτ, hσ, ?_⟩
  intro X hcard₀ hcard₁ κ hκ R i hcoef f hf hword e p
  have hσ₀ := zero_le_one.trans hσ
  have hσpos := zero_lt_one.trans_le hσ
  let g := spinNoise b
  let S := 2 * σ ^ 20
  let τ := 2 * g * σ ^ 20
  let t := τ ^ 2
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr hbpos)
  have hg₁ : g ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb₁)
  have hS : 1 ≤ S := by dsimp [S]; linarith [one_le_pow₀ (n := 20) hσ]
  have hτ₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have ht : t ≤ 1 / 4096 := (pow_le_pow_left₀ hτ₀ hτ 2).trans_eq (by norm_num)
  have hτ₁ : τ ≤ 1 := hτ.trans (by norm_num)
  have hτS : τ = g * S := by dsimp [τ, S]; ring
  have h₂ : b * τ ^ 2 = S ^ 2 := by rw [hτS]; exact (chart_powers (S := S) hbpos).1
  have h₄ : b * τ ^ 4 = g ^ 2 * S ^ 4 := by rw [hτS]; exact (chart_powers (S := S) hbpos).2
  have hnoise : b⁻¹ = g ^ 2 := (noise_sq hbpos.le).symm
  let T := X.per 0
  let K := foldKernel T.lift T.proj (convKer κ)
  let E := JointCoords X n
  let u := fun (p : E) x => clipCoord e (σ ^ 20) x p.1
  let v := fun (p : E) y => outputClip e σ p.2 y
  let q := fun (p : E) => spinChartReadAmbient e g σ p.1
  have hU : ∀ x : X.Grp 0, JetAt 4 (fun y : E => u y x) p A :=
    (hClip e σ hσ p).1
  have hV : ∀ y : X.Grp 1, JetAt 4 (fun x : E => v x y) p A :=
    (hClip e σ hσ p).2
  have hu (p : E) (x : X.Grp 0) : ‖u p x‖ ≤ 1 := clipCoord_norm e _ x p.1
  have huv (p : E) (x : X.Grp 0) : inner ℝ (e : Amb n) (u p x) = 0 :=
    clipCoord_tangent e _ x p.1
  have hq (p : E) (x : X.Grp 0) : (q p x : Amb n) =
      graphHeight t (u p x) • (e : Amb n) + τ • u p x :=
    chart_read_eq e hg.le hσpos hτ₁ x p.1
  let AK := fun p : E => spinActionFold T (fun x q =>
      b / 2 * ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z *
        inner ℝ (q x : Amb n) (q (x + z))) (q p) -
      S ^ 2 / 2 * (∑ x, ∑ y, K x y * inner ℝ (u p x) (u p y))
  let AP := fun p : E => ∑ o : X.Grp 0, localPolynomial (R.poly i) R.sym σ b
    (toPlane (T.lift o)) (fun y => q p (T.proj (toLattice y)))
  let AR := fun p : E => spinActionFold T (spinActionTranslate f) (q p)
  let AC := fun p : E => (b * τ ^ 4) * (∑ y, transitionBlockError X grid e t (u p) (v p) y)
  let AJ := fun p : E => (∑ x, Real.log (1 - t * ‖u p x‖ ^ 2)) / 2
  have jK : JetAt 4 AK p ((Fintype.card (X.Grp 0) : ℝ) ^ 2 * CK * g ^ 2 * S ^ 4) :=
    hKinetic p e u q T κ b τ g S σ hκ hσ hS ht h₂ h₄ htail hu huv hq hU
  have jP : JetAt 4 AP p ((Fintype.card (X.Grp 0) : ℝ) * CP * C_L * g ^ 2 * S ^ 6) := by
    rw [← hnoise]
    exact hPoly T p e b τ S σ C_L hb₁ hS hCL.le ht h₂ u q hu huv hq hU
      (R.poly i) σpoly hcoef R.sym
  have hN : 0 ≤ K₁ * g ^ 6 * σ ^ h := by positivity
  have jR : JetAt 4 AR p ((Fintype.card (X.Grp 0) : ℝ) * CR *
      (K₁ * g ^ 6 * σ ^ h) * σ ^ 128) :=
    hRemainder T p e u q σ g _ hσ hg hN hτ (hu p) hu huv hq hU f hf
      (fun ω q hω hlen => hword ω q hω (hlen.trans (by decide)))
  have hJc (y : X.Grp 1) :
      JetAt 4 (fun x : E => transitionBlockError X grid e t (u x) (v x) y) p
        (24 * CC * A ^ 4) :=
    hCost p e (fun p k => u p (T.siteOf grid (X.per 1) y k)) (fun p => v p y)
      (by rw [abs_of_nonneg (show 0 ≤ t from sq_nonneg τ)]; exact ht) hA (fun k => hu p _)
      (output_clip_properties e σ p.2 y).1 (fun k => hU _) (hV y)
  have jC : JetAt 4 AC p (g ^ 2 * S ^ 4 *
      ((Fintype.card (X.Grp 1) : ℝ) * (24 * CC * A ^ 4))) := by
    have H := (JetAt.sum Finset.univ (fun y _ => hJc y)).smul (b * τ ^ 4)
    simpa only [AC, h₄, smul_eq_mul, Real.norm_of_nonneg (by positivity : 0 ≤ g ^ 2 * S ^ 4),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using H
  have jJ : JetAt 4 AJ p ((1 / 2 : ℝ) *
      ((Fintype.card (X.Grp 0) : ℝ) * (t * (24 * CJ * A ^ 4)))) := by
    have hsite (x : X.Grp 0) : JetAt 4 (fun y : E => Real.log (1 - t * ‖u y x‖ ^ 2)) p
        (t * (24 * CJ * A ^ 4)) :=
      hArea (E := E) (p := p) (u := fun y => u y x) (sq_nonneg τ) ht hA (hu p x) (hU x)
    have H := (JetAt.sum Finset.univ (fun x _ => hsite x)).smul (1 / 2 : ℝ)
    have he : AJ = fun y => (1 / 2 : ℝ) • (∑ x, Real.log (1 - t * ‖u y x‖ ^ 2)) := by
      funext y
      dsimp [AJ]
      ring
    rw [he]
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using H
  change JetAt 4 (fun p => AK p + AP p + AR p + AC p + AJ p) p _
  exact sum_budget p AK AP AR AC AJ M CK CP CR CC CJ A C_L K₁ σ g h
    hM hCK hCP hCR hCC hCJ hA hCL hK₁ hσ hg hg₁ _ _
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hcard₀ hcard₁ jK jP jR jC jJ

end

end SigmaModel.SpinAuxPotential
