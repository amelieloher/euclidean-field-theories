module

public import SigmaModel.Proofs.Lift.Velocity.Assembly
public import SigmaModel.Proofs.Lift.Velocity.Box

/-!
LiftVelocityExpansion, L4022–L4026 and L4036–L4042.
The fixed-frame scalar inverse supplies the degree-one and degree-two polynomials.
-/

public section

open scoped Matrix Topology
open Set Filter MvPolynomial
namespace SigmaModel.LiftVelocity

open Bg LiftFlat LiftFlatScore
noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private theorem coord_norm_le {I : Type} [Fintype I] (p : I × Fin n → ℝ) (i : I) :
    ‖coordinatesAt p i‖ ≤ n * ‖p‖ := by
  have he : coordinatesAt p i = LiftFlatScore.siteVector i p := by
    ext k
    simp [coordinatesAt]
  rw [he]
  exact ((LiftFlatScore.siteVector i).le_opNorm p).trans
    (mul_le_mul_of_nonneg_right (LiftFlatScore.siteVector_norm i) (norm_nonneg _))

private theorem coefficient_on_box (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (x : LiftLabel (Fine D) n)
    (hs : 1 ≤ Real.log D.strength) (hg : 0 < spinNoise D.strength)
    (hsmall : spinNoise D.strength * n * Real.log D.strength ^ 55 ≤ 1 / 2)
    (hclip : (n : ℝ) * Real.log D.strength ^ 55 ≤ Real.log D.strength ^ 60)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α =
      spinNoise D.strength * ∑ j : Fin n,
        columnFun D e x j p * commonInverse D e α p (x.1,j) := by
  have hpn := box_norm D hs hp
  have hu (y : (liftAux L D.strength).Grp 1) :
      ‖coordinatesAt p.1 y‖ ≤ n * Real.log D.strength ^ 55 :=
    (coord_norm_le p.1 y).trans (mul_le_mul_of_nonneg_left
      ((le_max_left ‖p.1‖ ‖p.2‖).trans hpn) (Nat.cast_nonneg _))
  have hv (y : Fine D) : ‖coordinatesAt p.2 y‖ ≤ n * Real.log D.strength ^ 55 :=
    (coord_norm_le p.2 y).trans (mul_le_mul_of_nonneg_left
      ((le_max_right ‖p.1‖ ‖p.2‖).trans hpn) (Nat.cast_nonneg _))
  apply correction_columns D e α p (by linarith) hg.ne'
  · intro y
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    have hh := mul_le_mul_of_nonneg_left (hu y) hg.le
    linarith [show spinNoise D.strength * (n * Real.log D.strength ^ 55) =
      spinNoise D.strength * n * Real.log D.strength ^ 55 by ring]
  · intro y
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    have hh := mul_le_mul_of_nonneg_left (hv y) hg.le
    linarith [show spinNoise D.strength * (n * Real.log D.strength ^ 55) =
      spinNoise D.strength * n * Real.log D.strength ^ 55 by ring]
  · exact fun y => (hv y).trans hclip

private theorem inverse_poly_bound (P Q : D.InputCoord → Poly D)
    (Y : (liftAux L D.strength).Grp 1) (a B : ℝ) (ha : 0 < a)
    (h : ∑ i, Real.exp (a * (liftAux L D.strength).liftParentDist D.grid 0 i.1 Y) *
      (liftPolyNorm (D.polyWeight a Y) (P i) + liftPolyNorm (D.polyWeight a Y) (Q i)) ≤ B)
    (i : D.InputCoord) :
    liftPolyNorm (fun _ => 1) (P i) ≤ B ∧ liftPolyNorm (fun _ => 1) (Q i) ≤ B := by
  let w := D.polyWeight a Y
  have hw k : 0 ≤ w k := zero_le_one.trans (weight_one_le D _ ha.le Y k)
  have hp k : 0 ≤ liftPolyNorm w (P k) := polyNorm_nonneg w hw _
  have hq k : 0 ≤ liftPolyNorm w (Q k) := polyNorm_nonneg w hw _
  have hsum := (Finset.single_le_sum (f := fun k : D.InputCoord =>
      Real.exp (a * (liftAux L D.strength).liftParentDist D.grid 0 k.1 Y) *
        (liftPolyNorm w (P k) + liftPolyNorm w (Q k)))
    (fun k _ => mul_nonneg (Real.exp_nonneg _) (add_nonneg (hp k) (hq k)))
      (Finset.mem_univ i)).trans h
  have hle := (le_mul_of_one_le_left (add_nonneg (hp i) (hq i))
    (Real.one_le_exp (mul_nonneg ha.le (Tools.parentDist_nonneg _ _ _ _ _)))).trans hsum
  exact ⟨(polyNorm_mono (fun _ => zero_le_one) (weight_one_le D a ha.le Y) _).trans
    ((le_add_of_nonneg_right (hq i)).trans hle),
    (polyNorm_mono (fun _ => zero_le_one) (weight_one_le D a ha.le Y) _).trans
      ((le_add_of_nonneg_left (hp i)).trans hle)⟩

private theorem remainder_eq_sum (e : Sph n) (x : LiftLabel (Fine D) n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (P Q : D.InputCoord → Poly D) (p : D.CommonCoords)
    (hc : D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α =
      spinNoise D.strength * ∑ j : Fin n, columnFun D e x j p * commonInverse D e α p (x.1,j)) :
    let g := spinNoise D.strength
    D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α -
        g * D.evalCommon (correctionPoly₁ D e P x) p -
        g ^ 2 * D.evalCommon (correctionPoly₂ D e P Q x) p =
      ∑ j : Fin n, (g * (columnFun D e x j p * commonInverse D e α p (x.1,j)) -
        g * (columnConst e x.2 j * D.evalCommon (P (x.1,j)) p) -
        g ^ 2 * (columnConst e x.2 j * D.evalCommon (Q (x.1,j)) p +
          D.evalCommon (columnLin D e x j) p * D.evalCommon (P (x.1,j)) p)) := by
  dsimp only
  rw [hc]
  simp only [correctionPoly₁, correctionPoly₂, LiftStepData.evalCommon, map_sum, map_add,
    map_mul, eval_C, Finset.mul_sum, Finset.sum_sub_distrib]

/-- Transfer the input expansion to each rotation coefficient, including the
boundary of the box on which the input jets are prescribed. -/
theorem correction_error (e : Sph n) (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (P Q : D.InputCoord → Poly D) (hd : ∀ i, (P i).totalDegree ≤ 1 ∧ (Q i).totalDegree ≤ 2)
    (B M K : ℝ) (hB : 0 < B) (hM : 1 ≤ M) (hK : 0 < K) (k : ℕ)
    (hpoly : ∀ i, liftPolyNorm (fun _ => 1) (P i) ≤ B ∧
      liftPolyNorm (fun _ => 1) (Q i) ≤ B)
    (hjet : ∀ u v : Amb n, ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 → ∀ τ j,
      JetAt 2 (fun p => chartColumn p τ j) (e, u, v) M)
    (hs : 1 ≤ Real.log D.strength) (hg : 0 < spinNoise D.strength)
    (hg1 : spinNoise D.strength ≤ 1)
    (hsmall : spinNoise D.strength * n * Real.log D.strength ^ 55 ≤ 1 / 2)
    (hclip : (n : ℝ) * Real.log D.strength ^ 55 ≤ Real.log D.strength ^ 60)
    (h : ∀ i, LiftJetLe 2 (D.commonBox 55) (K * spinNoise D.strength ^ 2 *
      Real.log D.strength ^ k)
      (fun p => commonInverse D e α p i - D.evalCommon (P i) p -
        spinNoise D.strength * D.evalCommon (Q i) p))
    (x : LiftLabel (Fine D) n) :
    let H := 1 + K + 64 * B + M * (n + 1 : ℝ) ^ 2
    LiftJetLe 2 (D.commonBox 55) ((n + 1 : ℝ) * 16 * H ^ 2 *
      spinNoise D.strength ^ 3 * Real.log D.strength ^ (2 * max k 110))
      (fun p => D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α -
        spinNoise D.strength * D.evalCommon (correctionPoly₁ D e P x) p -
        spinNoise D.strength ^ 2 * D.evalCommon (correctionPoly₂ D e P Q x) p) := by
  dsimp only
  let s := Real.log D.strength
  let g := spinNoise D.strength
  let R := s ^ 55
  let H := 1 + K + 64 * B + M * (n + 1 : ℝ) ^ 2
  let t := max k 110
  let A := H * s ^ t
  let S := D.commonBox 55
  have hR : 1 ≤ R := one_le_pow₀ hs
  have hMn : 0 ≤ M * (n + 1 : ℝ) ^ 2 := by positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hA : 0 ≤ A := by positivity
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hst : 1 ≤ s ^ t := one_le_pow₀ hs
  have hRt : R ^ 2 ≤ s ^ t := by
    rw [show R ^ 2 = s ^ 110 by dsimp [R]; ring]
    exact pow_le_pow_right₀ hs (le_max_right _ _)
  have hKt : s ^ k ≤ s ^ t := pow_le_pow_right₀ hs (le_max_left _ _)
  have hMR : M * n * R ≤ A := by
    calc
      _ ≤ M * (n + 1 : ℝ) ^ 2 * R ^ 2 := by
        apply mul_le_mul
        · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        · nlinarith
        · positivity
        · positivity
      _ ≤ A := mul_le_mul (by dsimp [H]; linarith) hRt (by positivity) hH
  have hM0 : M ≤ A := by
    calc
      _ ≤ M * (n + 1 : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith)
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      _ ≤ H := by dsimp [H]; linarith
      _ ≤ A := le_mul_of_one_le_right hH hst
  have hpjet (p : D.CommonCoords) (hp : p ∈ S) (i : D.InputCoord) :
      JetAt 2 (D.evalCommon (P i)) p A ∧ JetAt 2 (D.evalCommon (Q i)) p A := by
    have hp' := box_norm D hs hp
    have hbnd (U : Poly D) (hu : liftPolyNorm (fun _ => 1) U ≤ B) :
        64 * R ^ 2 * liftPolyNorm (fun _ => 1) U ≤ A := by
      calc
        _ ≤ 64 * R ^ 2 * B := mul_le_mul_of_nonneg_left hu (by positivity)
        _ ≤ A := by
          change _ ≤ H * s ^ t
          rw [show 64 * R ^ 2 * B = 64 * B * R ^ 2 by ring]
          exact mul_le_mul (by dsimp [H]; linarith) hRt (by positivity) hH
    exact ⟨(evalCommon_jet D (P i) ((hd i).1.trans (by omega)) p R hR hp').mono
      (hbnd _ (hpoly i).1), (evalCommon_jet D (Q i) (hd i).2 p R hR hp').mono
      (hbnd _ (hpoly i).2)⟩
  have hmjet (p : D.CommonCoords) (hp : p ∈ S) (j : Fin n) :=
    column_taylor D e x j M R hM hR (fun u v hu hv => hjet u v hu hv x.2 j)
      hg.le hsmall p (box_norm D hs hp)
  let term (j : Fin n) (p : D.CommonCoords) := g * (columnFun D e x j p *
    commonInverse D e α p (x.1,j)) -
    g * (columnConst e x.2 j * D.evalCommon (P (x.1,j)) p) -
    g ^ 2 * (columnConst e x.2 j * D.evalCommon (Q (x.1,j)) p +
      D.evalCommon (columnLin D e x j) p * D.evalCommon (P (x.1,j)) p)
  have hI (i : D.InputCoord) : ContDiffOn ℝ 2 (fun p => commonInverse D e α p i) S := by
    have hp : ContDiffOn ℝ 2 (D.evalCommon (P i)) S :=
      fun p hp => ((hpjet p hp i).1.smooth).contDiffWithinAt
    have hq : ContDiffOn ℝ 2 (D.evalCommon (Q i)) S :=
      fun p hp => ((hpjet p hp i).2.smooth).contDiffWithinAt
    have hh : ContDiffOn ℝ 2 (fun p => (commonInverse D e α p i -
        D.evalCommon (P i) p - g * D.evalCommon (Q i) p) +
        D.evalCommon (P i) p + g * D.evalCommon (Q i) p) S :=
      ((h i).1.add hp).add (contDiffOn_const.mul hq)
    exact hh.congr fun p _ => by dsimp [g]; ring
  have hcd (j : Fin n) : ContDiffOn ℝ 2 (term j) S := by
    have hcol : ContDiffOn ℝ 2 (columnFun D e x j) S :=
      fun p hp => (hmjet p hp j).1.smooth.contDiffWithinAt
    have hlin : ContDiffOn ℝ 2 (D.evalCommon (columnLin D e x j)) S :=
      fun p hp => (hmjet p hp j).2.2.1.smooth.contDiffWithinAt
    have hp : ContDiffOn ℝ 2 (D.evalCommon (P (x.1,j))) S :=
      fun p hp => (hpjet p hp _).1.smooth.contDiffWithinAt
    have hq : ContDiffOn ℝ 2 (D.evalCommon (Q (x.1,j))) S :=
      fun p hp => (hpjet p hp _).2.smooth.contDiffWithinAt
    exact (contDiffOn_const.mul (hcol.mul (hI _))).sub
      (contDiffOn_const.mul (contDiffOn_const.mul hp)) |>.sub
      (contDiffOn_const.mul ((contDiffOn_const.mul hq).add (hlin.mul hp)))
  have heq : EqOn (fun p => D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α -
      g * D.evalCommon (correctionPoly₁ D e P x) p -
      g ^ 2 * D.evalCommon (correctionPoly₂ D e P Q x) p) (fun p => ∑ j, term j p) S :=
    fun p hp => remainder_eq_sum D e x α P Q p
      (coefficient_on_box D e α x hs hg hsmall hclip p hp)
  obtain ⟨hclosed, hconv, hint⟩ := box_geometry D hs
  apply jetLe_of_interior hclosed hconv hint
    ((ContDiffOn.sum fun j (_ : j ∈ Finset.univ) => hcd j).congr heq)
  intro r hr p hp
  have hps := interior_subset hp
  have hj (j : Fin n) : JetAt 2 (term j) p (16 * A ^ 2 * g ^ 3) := by
    obtain ⟨hm, hm₀, hm₁, hmR⟩ := hmjet p hps j
    obtain ⟨hp₁, hp₂⟩ := hpjet p hps (x.1,j)
    have hE : JetAt 2 (fun q => commonInverse D e α q (x.1,j) -
        D.evalCommon (P (x.1,j)) q - g * D.evalCommon (Q (x.1,j)) q) p (A * g ^ 2) := by
      refine ⟨(h (x.1,j)).1.contDiffAt (mem_interior_iff_mem_nhds.mp hp), fun i hi => ?_⟩
      refine ((h (x.1,j)).2 i hi p hps).trans ?_
      change K * g ^ 2 * s ^ k ≤ A * g ^ 2
      rw [show K * g ^ 2 * s ^ k = K * s ^ k * g ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by dsimp [H]; linarith) hKt
        (by positivity) hH) (sq_nonneg _)
    apply column_product_jet hg.le hg1 hA (hm.mono hM0) (hm₁.mono hMR) hp₁ hp₂ hE
    refine hmR.mono ?_
    change M * n ^ 2 * g ^ 2 * R ^ 2 ≤ H * s ^ t * g ^ 2
    rw [show M * n ^ 2 * g ^ 2 * R ^ 2 = M * n ^ 2 * R ^ 2 * g ^ 2 by ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine mul_le_mul ?_ hRt (by positivity) hH
    calc
      _ ≤ M * (n + 1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) (by linarith)
      _ ≤ H := by dsimp [H]; linarith
  have hsum := JetAt.sum Finset.univ (fun j _ => hj j)
  have hevent : (fun p => D.uncutCorrection (D.commonRead e p).1 (D.commonRead e p).2 x α -
      g * D.evalCommon (correctionPoly₁ D e P x) p -
      g ^ 2 * D.evalCommon (correctionPoly₂ D e P Q x) p) =ᶠ[𝓝 p] (fun p => ∑ j, term j p) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with q hq using heq hq
  have hfinal := (hsum.congr hevent).norm_le r hr
  refine hfinal.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change n * (16 * A ^ 2 * g ^ 3) ≤ (n + 1 : ℝ) * 16 * H ^ 2 * g ^ 3 * s ^ (2 * t)
  rw [Nat.mul_comm 2 t, pow_mul]
  dsimp [A]
  rw [mul_pow]
  have hh : (n : ℝ) ≤ n + 1 := by linarith
  calc
    _ = n * (16 * H ^ 2 * g ^ 3 * (s ^ t) ^ 2) := by ring
    _ ≤ (n + 1 : ℝ) * (16 * H ^ 2 * g ^ 3 * (s ^ t) ^ 2) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

end
end SigmaModel.LiftVelocity

namespace SigmaModel

open LiftVelocity LiftFlatScore
noncomputable section

/-- L4022–L4026, L4036–L4042, conditional on the independently stated inverse expansion. -/
theorem LiftVelocityExpansion.proof_of (hInv : LiftInverseSourceExpansion.Stmt) :
    LiftVelocityExpansion.Stmt := by
  intro n hn φ A F L inst hL σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨a, B, ha, hB, k, hi⟩ := hInv n hn φ A F L hL σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨M, hM, hcol⟩ := column_jet_bound n
  obtain ⟨bt, hbt, ht⟩ := velocity_threshold n
  let B' := (1 + Fintype.card (Bg.RotPlane n) : ℝ) *
    (M * (1 + 2 * n * Real.exp (a / 2 * L))) * B
  refine ⟨a / 2, B', by positivity, by positivity, 2 * max k 110, ?_⟩
  intro J Cjet
  obtain ⟨K, b₀, hK, hb₀, hstep⟩ := hi J Cjet
  let H := 1 + K + 64 * B + M * (n + 1 : ℝ) ^ 2
  refine ⟨(n + 1 : ℝ) * 16 * H ^ 2, max b₀ bt, by positivity,
    hb₀.trans_le (le_max_left _ _), ?_⟩
  intro D hD hlocal hJ hC hspec e α
  obtain ⟨P,Q,hdeg,hw,herr⟩ := hstep D ((le_max_left _ _).trans hD) hlocal hJ hC hspec e α
  obtain ⟨hs,hg,hg1,hsmall,hclip⟩ := ht D.strength ((le_max_right _ _).trans hD)
  refine ⟨correctionPoly₁ D e P, correctionPoly₂ D e P Q,
    correctionPoly_degrees D e P Q hdeg, ?_, ?_⟩
  · have hconst (τ : Bg.RotPlane n) (j : Fin n) : |columnConst e τ j| ≤ M := by
      simpa [columnConst, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        (hcol e 0 0 (by simp) (by simp) τ j).norm_le 0 (by omega)
    have hsl (τ : Bg.RotPlane n) (j : Fin n) : ‖columnSlope e τ j‖ ≤ M := by
      simpa [columnSlope, norm_iteratedFDeriv_one] using
        (hcol e 0 0 (by simp) (by simp) τ j).norm_le 1 (by omega)
    refine (correctionPoly_weight D hlocal.1 hlocal.2.1 e α.1 a M B ha hM
      hconst hsl P Q hw).trans ?_
    dsimp [B']
    gcongr
    linarith
  · intro x
    exact correction_error D e α P Q hdeg B M K hB hM hK k
      (inverse_poly_bound D P Q α.1 a B ha hw) (hcol e) hs hg hg1 hsmall hclip
      (by simpa only [commonInverse, hJ, hC] using herr) x

end
end SigmaModel

