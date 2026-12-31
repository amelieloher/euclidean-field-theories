module

public import YMFlow.M2.Proofs.ThirdGauge.Indep
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Taylor.Taylor16

/-!
# x.thirdgauge: `X_k = J_kX_{k+1} + Z_k` (10:273)

`J_{L,i+1} = J_L J_{L+1,i}` and the double sums `Σ_h Σ_g |J_L(e,h)| |J_{L+1,i}(h,g)| |Y_g|` are finite: for
`Y = B` by the row sums, for `Y = Z_{k+1+i}` almost surely since `E|Z_g| ≤ C`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The double sum `Σ_h Σ_g |K(e,h)| |K'(h,g)| w_g`. -/
@[expose] def dsum (K K' : Kern) (w : Link ℤ → ℝ≥0∞) (e : Link ℤ) : ℝ≥0∞ :=
  ∑' h, ∑' g, ENNReal.ofReal |K e h| * (ENNReal.ofReal |K' h g| * w g)

theorem summable_of_dsum {K K' : Kern} {Y : Field ℤ (Lie N)} {e : Link ℤ}
    (hfin : dsum K K' (fun g => ‖Y g‖ₑ) e ≠ ⊤) : Summable fun h => K e h • K'.act Y h := by
  refine Summable.of_enorm (ne_top_of_le_ne_top hfin ?_)
  unfold dsum
  refine ENNReal.tsum_le_tsum fun h => ?_
  rw [enorm_smul, Real.enorm_eq_ofReal_abs, ENNReal.tsum_mul_left]
  exact mul_le_mul_right (Lib.Resolvent.enorm_act_le K' Y h) _

theorem act_sum_of {K : Kern} {ι : Type} (s : Finset ι) (Y : ι → Field ℤ (Lie N)) (e : Link ℤ)
    (h : ∀ i ∈ s, Summable fun g => K e g • Y i g) :
    K.act (fun g => ∑ i ∈ s, Y i g) e = ∑ i ∈ s, K.act (Y i) e := by
  unfold Kern.act
  simp_rw [Finset.smul_sum]
  exact Summable.tsum_finsetSum h

theorem act_add_of {K : Kern} (Y Y' : Field ℤ (Lie N)) (e : Link ℤ)
    (h : Summable fun g => K e g • Y g) (h' : Summable fun g => K e g • Y' g) :
    K.act (Y + Y') e = K.act Y e + K.act Y' e := by
  unfold Kern.act
  simp_rw [Pi.add_apply, smul_add]
  exact h.tsum_add h'

theorem dsum_le {K K' : Kern} {SK SK' : ℝ≥0∞} (hK : ∀ f, ∑' g, ENNReal.ofReal |K f g| ≤ SK)
    (hK' : ∀ f, ∑' g, ENNReal.ofReal |K' f g| ≤ SK') {w : Link ℤ → ℝ≥0∞} {M : ℝ≥0∞}
    (hw : ∀ g, w g ≤ M) (e : Link ℤ) : dsum K K' w e ≤ SK * (SK' * M) := by
  unfold dsum
  calc ∑' h, ∑' g, ENNReal.ofReal |K e h| * (ENNReal.ofReal |K' h g| * w g)
      ≤ ∑' h, ENNReal.ofReal |K e h| * (SK' * M) := ENNReal.tsum_le_tsum fun h => by
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        calc ∑' g, ENNReal.ofReal |K' h g| * w g ≤ ∑' g, ENNReal.ofReal |K' h g| * M :=
              ENNReal.tsum_le_tsum fun g => mul_le_mul_right (hw g) _
          _ = (∑' g, ENNReal.ofReal |K' h g|) * M := ENNReal.tsum_mul_right
          _ ≤ SK' * M := mul_le_mul_left (hK' h) _
    _ = (∑' h, ENNReal.ofReal |K e h|) * (SK' * M) := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul_left (hK e) _

/-- Almost surely the double sums of a Gaussian field with bounded variances are finite. -/
theorem ae_dsum_ne_top {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Y : Ω₀ → Field ℤ (Lie N)} {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (hY : IsCentredGaussianField P Y Γ) {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ f a, Γ (f, a) (f, a) ≤ V)
    {K K' : Kern} {SK SK' : ℝ≥0∞} (hSK : SK ≠ ⊤) (hSK' : SK' ≠ ⊤)
    (hK : ∀ f, ∑' g, ENNReal.ofReal |K f g| ≤ SK) (hK' : ∀ f, ∑' g, ENNReal.ofReal |K' f g| ≤ SK') :
    ∀ᵐ ω ∂P, ∀ e, dsum K K' (fun g => ‖Y ω g‖ₑ) e ≠ ⊤ := by
  rw [ae_all_iff]
  intro e
  set M : ℝ≥0∞ := Fintype.card (LieIdx N) * ENNReal.ofReal (1 + V)
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hmg : ∀ g, Measurable fun ω => ‖Y ω g‖ₑ := fun g =>
    ((measurable_pi_apply g).comp hY.1).enorm
  have hmeas : Measurable fun ω => dsum K K' (fun g => ‖Y ω g‖ₑ) e := by
    unfold dsum
    exact Measurable.tsum fun h => Measurable.tsum fun g =>
      ((hmg g).const_mul _).const_mul _
  have hint : ∫⁻ ω, dsum K K' (fun g => ‖Y ω g‖ₑ) e ∂P ≤ SK * (SK' * M) := by
    unfold dsum
    rw [lintegral_tsum fun h => (Measurable.tsum fun g =>
      ((hmg g).const_mul _).const_mul _).aemeasurable]
    calc ∑' h, ∫⁻ ω, ∑' g, ENNReal.ofReal |K e h| * (ENNReal.ofReal |K' h g| * ‖Y ω g‖ₑ) ∂P
        = dsum K K' (fun g => ∫⁻ ω, ‖Y ω g‖ₑ ∂P) e := by
          unfold dsum
          refine tsum_congr fun h => ?_
          rw [lintegral_tsum fun g => (((hmg g).const_mul _).const_mul _).aemeasurable]
          refine tsum_congr fun g => ?_
          rw [lintegral_const_mul _ ((hmg g).const_mul _), lintegral_const_mul _ (hmg g)]
      _ ≤ SK * (SK' * M) := dsum_le hK hK' (fun g => lintegral_enorm_le hY hV0 hV g) e
  have hfin : ∫⁻ ω, dsum K K' (fun g => ‖Y ω g‖ₑ) e ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hSK (ENNReal.mul_ne_top hSK' hM)) hint
  filter_upwards [ae_lt_top hmeas hfin] with ω hω
  exact hω.ne

/-- **`X_k = J_{m'+k} X_{k+1} + Z_k`** where the double sums are finite. -/
theorem telescope_step {p : BlockParams} {m' n : ℕ} (B : Field ℤ (Lie N)) {Ω₀ : Type}
    (Z : ℕ → Ω₀ → Field ℤ (Lie N)) (ω : Ω₀) {k : ℕ} (hk : k < n) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq p ℓ f g| ≤ S)
    (hB : ∀ e, dsum (Jseq p (m' + k)) (Jmulti p (m' + (k + 1)) (n - (k + 1))) (fun g => ‖B g‖ₑ) e ≠ ⊤)
    (hZf : ∀ i < n - (k + 1), ∀ e,
      dsum (Jseq p (m' + k)) (Jmulti p (m' + (k + 1)) i) (fun g => ‖Z (k + 1 + i) ω g‖ₑ) e ≠ ⊤) :
    telescopeField p m' n B Z k ω =
      (Jseq p (m' + k)).act (telescopeField p m' n B Z (k + 1) ω) + Z k ω := by
  obtain ⟨r, hr⟩ : ∃ r, n - k = r + 1 := ⟨n - (k + 1), by omega⟩
  have hr' : n - (k + 1) = r := by omega
  rw [hr'] at hB hZf
  funext e
  unfold telescopeField
  rw [hr, hr', Pi.add_apply, Pi.add_apply]
  have hsZ : Summable fun g => Jseq p (m' + k) e g •
      (fun e => ∑ i ∈ Finset.range r, (Jmulti p (m' + (k + 1)) i).act (Z (k + 1 + i) ω) e) g := by
    simp_rw [Finset.smul_sum]
    exact summable_sum fun i hi => summable_of_dsum (hZf i (Finset.mem_range.1 hi) e)
  rw [act_add_of _ _ e (summable_of_dsum (hB e)) hsZ,
    act_sum_of _ _ e fun i hi => summable_of_dsum (hZf i (Finset.mem_range.1 hi) e),
    jmulti_succ_left hS hJ (m' + k) r,
    act_comp_of (K := Jseq p (m' + k)) (K' := Jmulti p (m' + k + 1) r) (hB e), Finset.sum_range_succ']
  have h0 : (Jmulti p (m' + k) 0).act (Z (k + 0) ω) e = Z k ω e := by
    show Kern.idK.act (Z (k + 0) ω) e = Z k ω e
    rw [Lib.Taylor.idK_act]; rfl
  have hi : ∀ i ∈ Finset.range r, (Jmulti p (m' + k) (i + 1)).act (Z (k + (i + 1)) ω) e =
      (Jseq p (m' + k)).act ((Jmulti p (m' + (k + 1)) i).act (Z (k + 1 + i) ω)) e := by
    intro i hi
    rw [jmulti_succ_left hS hJ (m' + k) i, show k + (i + 1) = k + 1 + i by omega]
    exact act_comp_of (K' := Jmulti p (m' + k + 1) i) (hZf i (Finset.mem_range.1 hi) e)
  rw [h0, Finset.sum_congr rfl hi]
  exact (add_assoc _ _ _).symm

/-- **Almost surely `X_k = J_{m'+k} X_{k+1} + Z_k`** for a bounded `B`. -/
theorem ae_telescope_step {p : BlockParams} {m' n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {Z : ℕ → Ω₀ → Field ℤ (Lie N)} (hZ : IsLevelFamily p m' n P Z) {T CU : ℝ}
    (hJ : ∀ ℓ f, ∑' g, ENNReal.ofReal |Jseq p ℓ f g| ≤ ENNReal.ofReal T)
    (hG : ∀ ℓ e e', |Gseq p ℓ e e'| ≤ CU) {B : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ g, ‖B g‖ ≤ M)
    {k : ℕ} (hk : k < n) :
    ∀ᵐ ω ∂P, telescopeField p m' n B Z k ω =
      (Jseq p (m' + k)).act (telescopeField p m' n B Z (k + 1) ω) + Z k ω := by
  haveI := hZ.1
  have hS : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCU : 0 ≤ CU := (abs_nonneg _).trans (hG 0 0 0)
  have hrow : ∀ L i f, ∑' g, ENNReal.ofReal |Jmulti p L i f g| ≤ ENNReal.ofReal T ^ i :=
    fun L i f => row_jmulti hJ L i f
  have hBf : ∀ e, dsum (Jseq p (m' + k)) (Jmulti p (m' + (k + 1)) (n - (k + 1)))
      (fun g => ‖B g‖ₑ) e ≠ ⊤ := fun e =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hS (ENNReal.mul_ne_top (ENNReal.pow_ne_top hS)
      ENNReal.ofReal_ne_top))
      (dsum_le (hJ _) (hrow _ _) (fun g => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB g)) e)
  have hi : ∀ i : ℕ, ∀ᵐ ω ∂P, i < n - (k + 1) → ∀ e,
      dsum (Jseq p (m' + k)) (Jmulti p (m' + (k + 1)) i) (fun g => ‖Z (k + 1 + i) ω g‖ₑ) e ≠ ⊤ := by
    intro i
    by_cases h : i < n - (k + 1)
    · have hg := hZ.2.2 ⟨k + 1 + i, by omega⟩
      have hV : ∀ (f : Link ℤ) (a : LieIdx N),
          scalarCov (Gseq p (m' + (k + 1 + i))) (f, a) (f, a) ≤ CU := fun f a => by
        simp only [scalarCov, if_true]
        exact (le_abs_self _).trans (hG _ _ _)
      filter_upwards [ae_dsum_ne_top hg hCU hV hS (ENNReal.pow_ne_top hS) (hJ _) (hrow _ i)]
        with ω hω _ e
      exact hω e
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' h
  filter_upwards [ae_all_iff.2 hi] with ω hω
  exact telescope_step B Z ω hk hS hJ hBf fun i hi' e => hω i hi' e

end YMFlow.M2.Proofs.ThirdGauge
