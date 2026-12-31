module

public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Sec08.Association.GaussianOrder
import KPZ.Proofs.Foundations.Gaussian.NoiseCoordinates
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Foundations.Probability.Freezing
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Freezing the orthogonal remainder of the white noise

The cell coordinates in the proof of Lemma 8.10 are normalized indicators.
A nonnegative translation along these indicators shifts only their
coordinates and leaves all evaluations of the orthogonal remainder unchanged.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace BigOperators

namespace KPZ

private theorem whiteNoise_eval_add_sum {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {n : ℕ} (e : Fin n → NoiseSpace l) (d : Fin n → ℝ) (r : NoiseSpace l) :
    ξ (r + ∑ i, d i • e i) =ᵐ[P] fun ω => ξ r ω + ∑ i, d i * ξ (e i) ω := by
  let L := Foundations.Noise.whiteNoiseToL2 hξ
  have heq : L (r + ∑ i, d i • e i) = L r + ∑ i, d i • L (e i) := by
    simp only [map_add, map_sum, map_smul]
  have hae (i : Fin n) : ⇑(d i • L (e i)) =ᵐ[P] fun ω => d i * ξ (e i) ω :=
    (Lp.coeFn_smul _ _).trans ((Foundations.Noise.whiteNoiseToL2_ae_eval hξ (e i)).mono
      fun ω hw => congrArg (d i * ·) hw)
  have hsum : ⇑(∑ i, d i • L (e i)) =ᵐ[P] fun ω => ∑ i, d i * ξ (e i) ω :=
    (Lp.coeFn_fun_finsetSum _ _).trans ((ae_all_iff.2 hae).mono fun ω hw =>
      Finset.sum_congr rfl fun i _ => hw i)
  refine (Foundations.Noise.whiteNoiseToL2_ae_eval hξ (r + ∑ i, d i • e i)).symm.trans ?_
  change ⇑(L (r + ∑ i, d i • e i)) =ᵐ[P] _
  rw [heq]
  exact (Lp.coeFn_add _ _).trans ((Foundations.Noise.whiteNoiseToL2_ae_eval hξ r).add hsum)

private theorem projected_version {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {n : ℕ} {e : Fin n → NoiseSpace l}
    (he : Orthonormal ℝ e) (hePos : ∀ i, 0 ≤ᵐ[spaceTimeMeasure l] e i)
    {h : ℕ → NoiseSpace l} {φ : (ℕ → ℝ) → ℝ} (hφ : Measurable φ)
    {K : ℝ} (hb : ∀ c, ‖φ c‖ ≤ K)
    (hshift : ∀ f : NoiseSpace l, 0 ≤ᵐ[spaceTimeMeasure l] f →
      ∀ᵐ ω ∂P, φ (fun k => ξ (h k) ω) ≤ φ (fun k => ξ (h k) ω + ⟪f, h k⟫_ℝ)) :
    ∃ U : (Fin n → ℝ) → ℝ, Measurable U ∧ (∀ x, ‖U x‖ ≤ K) ∧
      (∀ d : Fin n → ℝ, 0 ≤ d → ∀ᵐ x ∂(P.map (fun ω i => ξ (e i) ω)), U x ≤ U (x + d)) ∧
      condExp (MeasurableSpace.comap (fun ω i => ξ (e i) ω) inferInstance) P
        (fun ω => φ (fun k => ξ (h k) ω)) =ᵐ[P] fun ω => U (fun i => ξ (e i) ω) := by
  let H := NoiseSpace l
  let coef (i : Fin n) (k : ℕ) := ⟪e i, h k⟫_ℝ
  let r (k : ℕ) : H := h k - ∑ i, coef i k • e i
  have hor (i j : Fin n) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp he) i j
  have hz (i : Fin n) (k : ℕ) : ⟪e i, r k⟫_ℝ = 0 := by
    have hs : ⟪e i, ∑ j, coef j k • e j⟫_ℝ = coef i k := by
      simp only [inner_sum, real_inner_smul_right, hor, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change ⟪e i, h k - ∑ j, coef j k • e j⟫_ℝ = 0
    rw [inner_sub_right, hs, sub_self]
  let X : Ω → (Fin n → ℝ) := fun ω i => ξ (e i) ω
  let R : Ω → (ℕ → ℝ) := fun ω k => ξ (r k) ω
  have hX : Measurable X :=
    Measurable.of_eval fun i => Foundations.Noise.measurable_eval hξ (e i)
  have hR : Measurable R :=
    Measurable.of_eval fun k => Foundations.Noise.measurable_eval hξ (r k)
  have hind : IndepFun X R P := by
    have hg : IsGaussianProcess (Sum.elim (ξ ∘ e) (ξ ∘ r)) P := by
      have eq : Sum.elim (ξ ∘ e) (ξ ∘ r) = ξ ∘ Sum.elim e r := by
        funext u
        cases u <;> rfl
      rw [eq]
      exact hξ.isGaussianProcess.comp_right _
    refine hg.indepFun_of_covariance_eq_zero
      (fun i => (Foundations.Noise.measurable_eval hξ (e i)).aemeasurable)
      (fun k => (Foundations.Noise.measurable_eval hξ (r k)).aemeasurable) fun i k => ?_
    change cov[ξ (e i), ξ (r k); P] = 0
    rw [covariance_eq_sub (Foundations.Noise.memLp_eval hξ _) (Foundations.Noise.memLp_eval hξ _),
      hξ.integral_eq_zero, zero_mul, sub_zero]
    exact (hξ.integral_mul _ _).trans (hz i k)
  let T : (Fin n → ℝ) × (ℕ → ℝ) → (ℕ → ℝ) :=
    fun p k => p.2 k + ∑ i, coef i k * p.1 i
  have hT : Measurable T := Measurable.of_eval fun k =>
    ((measurable_pi_apply k).comp measurable_snd).add
      (Finset.measurable_sum _ fun i _ => measurable_const.mul
        ((measurable_pi_apply i).comp measurable_fst))
  let Φ : (Fin n → ℝ) × (ℕ → ℝ) → ℝ := φ ∘ T
  have hΦ : Measurable Φ := hφ.comp hT
  have hΦB (p : (Fin n → ℝ) × (ℕ → ℝ)) : ‖Φ p‖ ≤ K := hb _
  have heval : ∀ᵐ ω ∂P, ∀ k, ξ (h k) ω = T (X ω, R ω) k := by
    refine ae_all_iff.2 fun k => ?_
    have hr : r k + ∑ i, coef i k • e i = h k := sub_add_cancel _ _
    change ξ (h k) =ᵐ[P] fun ω => ξ (r k) ω + ∑ i, coef i k * ξ (e i) ω
    simpa only [hr] using whiteNoise_eval_add_sum hξ e (fun i => coef i k) (r k)
  have hdiag : (fun ω => φ (fun k => ξ (h k) ω)) =ᵐ[P] fun ω => Φ (X ω, R ω) :=
    heval.mono fun ω hw => congrArg φ (funext hw)
  let U (x : Fin n → ℝ) := ∫ y, Φ (x, y) ∂(P.map R)
  have hmU : Measurable U := hΦ.stronglyMeasurable.integral_prod_right'.measurable
  have hboundU (x : Fin n → ℝ) : ‖U x‖ ≤ K := by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P.map R) (ae_of_all _ fun y => hΦB (x, y)))
  refine ⟨U, hmU, hboundU, ?_, ?_⟩
  · intro d hd
    let v : H := ∑ i, d i • e i
    have hv : 0 ≤ᵐ[spaceTimeMeasure l] v := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => d i • e i), ae_all_iff.2 hePos,
        ae_all_iff.2 (fun i => Lp.coeFn_smul (d i) (e i))] with p hs hp hsm
      change 0 ≤ v p
      rw [show v p = ∑ i, (d i • e i) p from hs]
      exact Finset.sum_nonneg fun i _ => by
        rw [show (d i • e i) p = d i * e i p from hsm i]
        exact mul_nonneg (hd i) (hp i)
    have ht (x : Fin n → ℝ) (y : ℕ → ℝ) (k : ℕ) :
        T (x + d, y) k = T (x, y) k + ⟪v, h k⟫_ℝ := by
      have heq : ⟪v, h k⟫_ℝ = ∑ i, coef i k * d i := by
        calc
          _ = ∑ i, ⟪d i • e i, h k⟫_ℝ := sum_inner Finset.univ (fun i => d i • e i) (h k)
          _ = _ := Finset.sum_congr rfl fun i _ => by
            rw [real_inner_smul_left, mul_comm]
      simp only [T, Pi.add_apply, mul_add, Finset.sum_add_distrib, heq, add_assoc]
    let A : Set ((Fin n → ℝ) × (ℕ → ℝ)) := {p | Φ p ≤ Φ (p.1 + d, p.2)}
    have hA : MeasurableSet A := measurableSet_le hΦ
      (hΦ.comp ((measurable_fst.add measurable_const).prodMk measurable_snd))
    have hpush : ∀ᵐ p ∂P.map (fun ω => (X ω, R ω)), p ∈ A :=
      (ae_map_iff (hX.prodMk hR).aemeasurable hA).2 (by
        filter_upwards [heval, hshift v hv] with ω hw hs
        change φ (T (X ω, R ω)) ≤ φ (T (X ω + d, R ω))
        have hu : (fun k => ξ (h k) ω) = T (X ω, R ω) := funext hw
        have hshifted : (fun k => ξ (h k) ω + ⟪v, h k⟫_ℝ) =
            T (X ω + d, R ω) := funext fun k => (congrArg (· + ⟪v, h k⟫_ℝ) (hw k)).trans
              (ht _ _ k).symm
        rwa [hu, hshifted] at hs)
    rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hR.aemeasurable] at hpush
    filter_upwards [Measure.ae_ae_of_ae_prod hpush] with x hx
    have hi (z : Fin n → ℝ) : Integrable (fun y => Φ (z, y)) (P.map R) :=
      .of_bound (hΦ.comp measurable_prodMk_left).aestronglyMeasurable K (ae_of_all _ fun y => hΦB _)
    exact integral_mono_ae (hi x) (hi (x + d)) hx
  · let G : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
    let : MeasurableSpace Ω := mΩ
    have hG : G ≤ mΩ := hX.comap_le
    let Ψ : Ω × (ℕ → ℝ) → ℝ := fun p => Φ (X p.1, p.2)
    have hΨ : Measurable[G.prod inferInstance] Ψ :=
      hΦ.comp ((Measurable.of_comap_le (show MeasurableSpace.comap X inferInstance ≤ G from le_rfl)).comp
        measurable_fst |>.prodMk measurable_snd)
    have hI : Integrable (fun ω => Φ (X ω, R ω)) P :=
      .of_bound (hΦ.comp (hX.prodMk hR)).aestronglyMeasurable K (ae_of_all _ fun ω => hΦB _)
    have hi : Indep G (MeasurableSpace.comap R inferInstance) P := hind
    exact (condExp_congr_ae hdiag).trans
      ((Foundations.freezing Ω (ℕ → ℝ) P R hR (P.map R) rfl G hG hi).2 Ψ hΨ hI)

private theorem cell_law {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {n : ℕ} {e : Fin n → NoiseSpace l}
    (he : Orthonormal ℝ e) :
    MeasurePreserving (fun ω i => ξ (e i) ω) P
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  have hmeas : ∀ i, Measurable (ξ (e i)) := fun i =>
    Foundations.Noise.measurable_eval hξ (e i)
  have hor : Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0 := fun i j hij =>
    ((orthonormal_iff_ite.mp he) i j).trans (ite_eq_right hij)
  obtain ⟨hind, hvar⟩ := (Foundations.noiseCoordinates l Ω P ξ hξ).1 e hor
  refine ⟨Measurable.of_eval hmeas, ?_⟩
  rw [hind.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)]
  congr 1
  funext i
  simpa only [he.nnnorm_eq_one i, one_pow] using hvar i

/-- Conditional expectations of bounded increasing observables on finitely many
nonnegative orthonormal coordinates satisfy the covariance inequality. -/
public theorem association_finite_projection {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {n : ℕ} {e : Fin n → NoiseSpace l}
    (he : Orthonormal ℝ e) (hePos : ∀ i, 0 ≤ᵐ[spaceTimeMeasure l] e i)
    {F G : Ω → ℝ} (hF : IsNondecreasingInNoise ξ P F) (hG : IsNondecreasingInNoise ξ P G)
    {K : ℝ} (hbF : ∀ᵐ ω ∂P, ‖F ω‖ ≤ K) (hbG : ∀ᵐ ω ∂P, ‖G ω‖ ≤ K) :
    (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P) ≤
      ∫ ω, condExp (MeasurableSpace.comap (fun ω i => ξ (e i) ω) inferInstance) P F ω *
        condExp (MeasurableSpace.comap (fun ω i => ξ (e i) ω) inferInstance) P G ω ∂P := by
  have hK : 0 ≤ K := by
    obtain ⟨ω, hω⟩ := hbF.exists
    exact (norm_nonneg (F ω)).trans hω
  let cut (x : ℝ) := max (-K) (min K x)
  have hcut : Measurable cut := measurable_const.max (measurable_const.min measurable_id)
  have hcutM : Monotone cut := monotone_const.max (monotone_const.min monotone_id)
  have hcutB (x : ℝ) : ‖cut x‖ ≤ K := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hK).trans hK) (min_le_left _ _)⟩
  let X : Ω → (Fin n → ℝ) := fun ω i => ξ (e i) ω
  let L : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  let : MeasurableSpace Ω := mΩ
  have hX : MeasurePreserving X P (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
    cell_law hξ he
  have rep {W : Ω → ℝ} (hW : IsNondecreasingInNoise ξ P W) (hb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ K) :
      ∃ U : (Fin n → ℝ) → ℝ, Measurable U ∧ (∀ x, ‖U x‖ ≤ K) ∧
        (∀ d : Fin n → ℝ, 0 ≤ d → ∀ᵐ x ∂(P.map X), U x ≤ U (x + d)) ∧
        condExp L P W =ᵐ[P] fun ω => U (X ω) := by
    obtain ⟨h, φ, hm, heq, hshift⟩ := hW
    have hw : W =ᵐ[P] fun ω => cut (φ (fun k => ξ (h k) ω)) := by
      filter_upwards [heq, hb] with ω hω hωb
      have hh := abs_le.mp (by simpa only [Real.norm_eq_abs] using hωb)
      rw [← hω]
      change W ω = max (-K) (min K (W ω))
      rw [min_eq_right hh.2, max_eq_right hh.1]
    obtain ⟨U, hmU, hBU, hSU, hEU⟩ := projected_version hξ he hePos (h := h)
      (hcut.comp hm) (fun _ => hcutB _) (fun d hd => (hshift d hd).mono fun _ hz => hcutM hz)
    exact ⟨U, hmU, hBU, hSU, (condExp_congr_ae hw).trans hEU⟩
  obtain ⟨U, hmU, hBU, hSU, hEU⟩ := rep hF hbF
  obtain ⟨V, hmV, hBV, hSV, hEV⟩ := rep hG hbG
  rw [hX.map_eq] at hSU hSV
  have avg {W : Ω → ℝ} {w : (Fin n → ℝ) → ℝ} (hm : Measurable w)
      (hw : condExp L P W =ᵐ[P] fun ω => w (X ω)) :
      (∫ ω, W ω ∂P) = ∫ y, w y ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
    rw [← integral_condExp hX.measurable.comap_le, integral_congr_ae hw, ← hX.map_eq,
      integral_map hX.measurable.aemeasurable hm.aestronglyMeasurable]
  change _ ≤ ∫ ω, condExp L P F ω * condExp L P G ω ∂P
  have hUV : (fun ω => condExp L P F ω * condExp L P G ω) =ᵐ[P]
      fun ω => U (X ω) * V (X ω) := hEU.mul hEV
  rw [avg hmU hEU, avg hmV hEV, integral_congr_ae hUV,
    ← integral_map hX.measurable.aemeasurable
      (f := fun x => U x * V x) (hmU.mul hmV).aestronglyMeasurable, hX.map_eq]
  exact gaussianProduct_covariance_nonnegative n hmU hmV hBU hBV hSU hSV

end KPZ
