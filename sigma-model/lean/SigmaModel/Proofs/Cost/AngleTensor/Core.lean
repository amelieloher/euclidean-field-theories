module

public import SigmaModel.Proofs.Cost.AngleTensor.Average
public import SigmaModel.Proofs.Cost.AngleTensor.Ancestors
public import SigmaModel.Proofs.Cost.AngleTensor.Scales
public import SigmaModel.Proofs.Cost.AngleTensor.PredictionData

/-!
# Spatial second-harmonic estimate

The early defects (L5020–L5024), the short terminal interval (L5025–L5032)
and their combination, on a prefix ending at the specified coarse spin.
-/

public section

open MeasureTheory Classical
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel.CostAngleTensor

noncomputable section

variable {n L l h : ℕ} {φ : ℝ → ℝ} {X : TorusChain}
  {β : ℝ} {b B : ℕ → ℝ} {p : ℝ≥0}
  {C : ℕ → Lattice → Lattice → ℝ} {K : ℝ} {d : ℕ}

local notation "gOrd" => (fun _ : ℕ => ordinaryGrid φ L)
local notation "jEnd" => (l + h)
local notation "μH" => (X.locHistoryLaw (n := n) gOrd b β jEnd)
local notation "Bend" => B jEnd

/-- The estimates used on one history, all at the same moment and with a common
constant. The constant is chosen independently of the history and the fibre. -/
structure TensorInputs (D : SpinPredictionData n 2 gOrd b l) : Prop where
  dim : 3 ≤ n
  side : 3 ≤ L
  moment : 2 ≤ p
  large : 1 ≤ K
  compat : X.IsCompatible gOrd jEnd
  regular : ∃ Ag : ℕ → ℝ, ∀ i < jEnd, (gOrd i).IsRegular Ag ∧ 0 < b i
  remaining : ∀ i ≤ jEnd, IsRemaining n β ((L : ℝ) ^ i) (B i)
  strength : 1 ≤ Bend ∧ ∀ i ≤ jEnd, Bend / 2 ≤ b i
  lag : (h : ℝ) ≤ 2 * Bend ^ (2 / 3 : ℝ)
  gamma : stiffGamma n L ≤ K
  logSide : 1 + (Real.log L)⁻¹ ≤ K
  tests : SpinPredictionTests C B jEnd K d D
  moments : SpinPredictionMoments C B jEnd β p 5 K X D
  moments2 : SpinPredictionMoments C B jEnd β (2 * p) 5 K X D
  grouped : ∀ (m : ℕ) (hm : m < h), ∀ c : Lattice →₀ ℝ,
    SpinLpLe μH p (fun q => c.sum fun x a =>
      a • D.defect X m x (q ⟨l + m, by omega⟩) (q ⟨l + m + 1, by omega⟩))
      (K * (spinNoise (b (l + m)) *
        Real.sqrt (∑ y, spinAncestorMass (X.per (l + m)) gOrd l m c y ^ 2) +
        (b (l + m)) ^ (-5 : ℝ) * c.sum (fun _ t => |t|)))
  chord : ∀ (m : ℕ) (hm : m ≤ h), ∀ x : Lattice, ∀ y : X.Grp jEnd,
    (X.per jEnd).proj (ancestor gOrd l x h) = y →
    SpinLpLe μH (2 * p)
      (fun q => (q ⟨l + m, by omega⟩ ((X.per (l + m)).proj (ancestor gOrd l x m)) : Amb n) -
         q ⟨jEnd, by omega⟩ y) (K * Real.sqrt (((h - m : ℕ) : ℝ) / Bend))

variable {D : SpinPredictionData n 2 (fun _ => ordinaryGrid φ L) b l}
variable (I : TensorInputs (h := h) (L := L) (φ := φ) (X := X) (B := B) (C := C)
  (β := β) (p := p) (K := K) (d := d) D)

include I in
private theorem remaining_lower (m : ℕ) (hm : m ≤ h) : Bend ≤ B (l + m) :=
  SpinPredictionBounds.remaining_anti I.dim (by have := I.side; omega)
    (I.remaining _ (by omega)) (I.remaining _ le_rfl) (by omega)

include I in
private theorem amp_bound (m : ℕ) (hm : m ≤ h) (x : Lattice) :
    |D.amplitude m x| ≤ 2 * K := by
  have hK : 0 ≤ K := by linarith [I.large]
  have hB := I.strength.1.trans (remaining_lower I m hm)
  have hBl := I.strength.1.trans (remaining_lower I 0 (by omega))
  have hanti := SpinPredictionBounds.remaining_anti I.dim (by have := I.side; omega)
    (I.remaining l (by omega)) (I.remaining (l + m) (by omega)) (by omega)
  have hZ : 0 < spinAmplitude n 2 (B l) (B (l + m)) := by
    unfold spinAmplitude
    positivity
  have hZ1 : spinAmplitude n 2 (B l) (B (l + m)) ≤ 1 := by
    unfold spinAmplitude
    exact Real.rpow_le_one (by positivity) ((div_le_one (by linarith)).mpr hanti)
      (nu_two_bounds I.dim).1
  have hb := (I.tests m (by omega) x).2.2.2.2.2.1
  have hb' : |D.amplitude m x / spinAmplitude n 2 (B l) (B (l + m))| ≤ K + 1 := by
    have hh := (abs_add_le (D.amplitude m x / spinAmplitude n 2 (B l) (B (l + m)) - 1) 1)
    rw [sub_add_cancel, abs_one] at hh
    exact hh.trans (add_le_add (hb.trans (div_le_self hK hB)) le_rfl)
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ] at hb'
  exact hb'.trans ((mul_le_of_le_one_right (by have := I.large; positivity) hZ1).trans (by
    linarith [I.large]))

include I in
private theorem amp_endpoint (m : ℕ) (hm : m ≤ h) (x : Lattice) :
    |D.amplitude m x - spinAmplitude n 2 (B l) Bend| ≤
      (K + 6 * K * ((h - m : ℕ) : ℝ)) / Bend := by
  have hK : 0 ≤ K := by linarith [I.large]
  have hB := I.strength.1
  have hBi := hB.trans (remaining_lower I m hm)
  have hanti := SpinPredictionBounds.remaining_anti I.dim (by have := I.side; omega)
    (I.remaining l (by omega)) (I.remaining (l + m) (by omega)) (by omega)
  let Z := spinAmplitude n 2 (B l) (B (l + m))
  have hZ : 0 < Z := by
    have hbl : 0 < B l := (by linarith : 0 < B (l + m)).trans_le hanti
    dsimp [Z, spinAmplitude]
    positivity
  have hZ1 : Z ≤ 1 := by
    have hBl : 0 < B l := (by linarith : 0 < B (l + m)).trans_le hanti
    dsimp [Z, spinAmplitude]
    exact Real.rpow_le_one (by positivity)
      ((div_le_one (by linarith)).mpr hanti) (nu_two_bounds I.dim).1
  have ha := (I.tests m (by omega) x).2.2.2.2.2.1
  change |D.amplitude m x / Z - 1| ≤ K / B (l + m) at ha
  have hdiv : |D.amplitude m x - Z| ≤ K / Bend := by
    have he : D.amplitude m x / Z - 1 = (D.amplitude m x - Z) / Z := by field_simp
    rw [he, abs_div, abs_of_pos hZ, div_le_iff₀ hZ] at ha
    exact ha.trans ((mul_le_of_le_one_right (by positivity) hZ1).trans
      (div_le_div_of_nonneg_left (by have := I.large; linarith) (by linarith)
        (remaining_lower I m hm)))
  have hstep := (SpinPredictionBounds.remaining_spacing I.dim
    (by have := I.side; omega) (I.remaining (l + m) (by omega))
      (I.remaining jEnd le_rfl) (by omega) hB).2
  refine (abs_sub_le (D.amplitude m x) Z _).trans ?_
  have hend := amplitude_endpoint I.dim (by linarith) (remaining_lower I m hm) hanti
  change |Z - spinAmplitude n 2 (B l) Bend| ≤ _ at hend
  have hstep' : B (l + m) - Bend ≤ 2 * K * ((h - m : ℕ) : ℝ) := by
    rw [show l + h - (l + m) = h - m by omega] at hstep
    exact hstep.trans (by gcongr; exact I.gamma)
  calc
    _ ≤ K / Bend + 3 * (B (l + m) - Bend) / Bend := add_le_add hdiv hend
    _ ≤ _ := by
      rw [add_div]
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right (by linarith [hstep']) (by linarith)

include I in
theorem early_errors (y : X.Grp jEnd) :
    let S := Finset.univ.filter (fun x => X.liftAncestor gOrd l h x = y)
    let m := h - ⌈Real.log Bend / Real.log L⌉₊
    let V := fun r q => (S.card : ℝ)⁻¹ • ∑ x ∈ S,
      D.amplitude r ((X.per l).lift x) • historyTest D X h r ((X.per l).lift x) q
    SpinLpLe μH p (V 0 - V m) (132 * K ^ 2 / Bend) := by
  intro S m V
  have hL : 0 < L := by have := I.side; omega
  have hm : m ≤ h := Nat.sub_le _ _
  have hK : 0 ≤ K := by have := I.large; linarith
  have hB : 0 < Bend := by linarith [I.strength.1]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hS : (S.card : ℝ) = (L : ℝ) ^ (2 * h) :=
    ancestor_fibre_card hL I.compat l h le_rfl y
  have hSpos : 0 < (S.card : ℝ) := by rw [hS]; positivity
  let Δ := fun i (q : X.LocHistory jEnd n) => (S.card : ℝ)⁻¹ • ∑ x ∈ S,
    D.amplitude i ((X.per l).lift x) •
      (historyTest D X h i ((X.per l).lift x) q -
       D.factor i ((X.per l).lift x) • historyTest D X h (i + 1) ((X.per l).lift x) q)
  have htel : V 0 - V m = ∑ i ∈ Finset.range m, Δ i := by
    ext q : 1
    simp only [V, Δ, Pi.sub_apply, Finset.sum_apply,
      SpinPredictionData.amplitude, Finset.prod_range_zero, one_smul]
    exact averaged_telescope S (S.card : ℝ)⁻¹
      (fun x i => historyTest D X h i ((X.per l).lift x) q)
      (fun x i => D.factor i ((X.per l).lift x)) m
  let budget := fun i => 2 * K ^ 2 *
    (2 * spinNoise Bend * ((L : ℝ) ^ i / (L : ℝ) ^ h) + 32 / Bend ^ 5)
  have hd (i : ℕ) (hi : i ∈ Finset.range m) : SpinLpLe μH p (Δ i) (budget i) := by
    have hi' : i < h := (Finset.mem_range.mp hi).trans_le hm
    let a := fun x => D.amplitude i ((X.per l).lift x)
    let c := liftCoefficients X l S (fun x => (S.card : ℝ)⁻¹ * a x)
    have hmass := ancestor_mass_l2 hL I.compat l h i le_rfl hi'.le y a (2 * K)
      (by positivity) (fun x => amp_bound I i hi'.le _)
    have hdelta := I.grouped i hi' c
    have heq : (fun q => c.sum fun x a =>
      a • D.defect X i x (q ⟨l + i, by omega⟩) (q ⟨l + i + 1, by omega⟩)) = Δ i := by
      funext q
      dsimp only [c, Δ, a]
      rw [liftCoefficients_sum _ _ _ _ (by simp), Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [mul_smul, historyTest_at i hi'.le, historyTest_at (i + 1) (by omega)]
      rfl
    rw [heq] at hdelta
    apply hdelta.mono
    have hn := noise_bounds I.strength.1 (I.strength.2 (l + i) (by omega))
    dsimp [budget]
    calc
      _ ≤ K * ((2 * spinNoise Bend) * (2 * K * ((L : ℝ) ^ i / (L : ℝ) ^ h)) +
          (32 / Bend ^ 5) * (2 * K)) := by
        have hmass0 : 0 ≤ c.sum (fun _ t => |t|) := by
          unfold Finsupp.sum
          positivity
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul hn.1 hmass.2 (Real.sqrt_nonneg _)
            (by unfold spinNoise; positivity))
            (mul_le_mul hn.2.2.2 hmass.1 hmass0 (by positivity))) hK
      _ = _ := by ring
  rw [htel]
  apply (SpinLpLe.sum (one_le_two.trans I.moment) _ Δ budget hd
    (fun i _ => by dsimp [budget, spinNoise]; positivity)).mono
  dsimp [budget]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (truncated_error_sum I.side I.strength.1 h I.lag)
    (by positivity : 0 ≤ 2 * K ^ 2)).trans_eq ?_
  ring

include I in
private theorem endpoint_budget (y : X.Grp jEnd) (m : ℕ) (hm : m ≤ h)
    (hshort : ((h - m : ℕ) : ℝ) ≤ K * (1 + Real.log Bend))
    (c : ℝ) (hc : 0 < c)
    (hproj : ∀ (e z v : Sph n) (a : ℝ), 0 ≤ a → a ≤ 1 →
      let G := a • harmonic 2 (v : Amb n)
      ‖tangentMatrix e * tensorMatrix G * tangentMatrix e + (c / n) • tangentMatrix e‖ ≤
        K * (‖G - harmonic 2 (e : Amb n)‖ ^ 2 + |inner ℝ G (harmonic 2 (z : Amb n)) - 1|))
    (hLip : ∀ e v : Sph n,
      ‖harmonic 2 (e : Amb n) - harmonic 2 (v : Amb n)‖ ≤ K * ‖(e : Amb n) - v‖)
    (x : Lattice) (hx : (X.per jEnd).proj (ancestor gOrd l x h) = y) :
    let σ := 1 + Real.log Bend
    let W := 10 * K + K ^ 2 * (K + 1)
    let A := ‖tensorMatrixCLM n‖ * (8 * K) + K * (W ^ 2 + 10 * K)
    let F := historyTest D X h m x
    let e := fun q : X.LocHistory jEnd n => q ⟨jEnd, by omega⟩ y
    SpinLpLe μH p (fun q => tangentMatrix (e q) * tensorMatrix (F q) * tangentMatrix (e q) +
      (c / n) • tangentMatrix (e q)) (A * (σ ^ 2 / Bend)) := by
  intro σ W A F e
  have hK : 0 ≤ K := by have := I.large; linarith
  have hB : 0 < Bend := by linarith [I.strength.1]
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith [Real.log_nonneg I.strength.1]
  let z := historyCentre (_D := D) X m hm x
  let G := historyLinear (n := n) (g := gOrd) (b := b) (l := l) X C m hm x
  let Ez := fun q => harmonic 2 (z q : Amb n)
  let Ee := fun q => harmonic 2 (e q : Amb n)
  have he : Measurable e := by dsimp [e]; fun_prop
  have hz : Measurable z := historyCentre_measurable m hm x
  have hEz : StronglyMeasurable Ez :=
    ((measurable_harmonic 2).comp (measurable_subtype_coe.comp hz)).stronglyMeasurable
  obtain ⟨Ag, hr⟩ := I.regular
  obtain ⟨hFz, hrad, hFG⟩ := history_moments I.dim I.compat hr I.moments m hm x
  obtain ⟨hFz2, _, hFG2⟩ := history_moments I.dim I.compat hr I.moments2 m hm x
  have hF : StronglyMeasurable F := by
    have hh := hFz.1.add hEz
    change StronglyMeasurable ((F - Ez) + Ez) at hh
    rwa [sub_add_cancel] at hh
  have hG : StronglyMeasurable G := by
    have hh := hF.sub hFG.1
    change StronglyMeasurable (F - (F - G)) at hh
    rwa [sub_sub_cancel] at hh
  have hch := I.chord m hm x y hx
  have hnoise := noise_bounds I.strength.1 (I.strength.2 (l + m) (by omega))
  have hFG' : SpinLpLe μH p (F - G) (8 * K / Bend) :=
    hFG.mono (by calc
      _ ≤ K * (8 / Bend) := mul_le_mul_of_nonneg_left hnoise.2.2.1 hK
      _ = _ := by ring)
  have hrad' : SpinLpLe μH p (fun q => inner ℝ (F q) (Ez q) - 1) (2 * K / Bend) :=
    hrad.mono (by calc
      _ ≤ K * (2 / Bend) := mul_le_mul_of_nonneg_left hnoise.2.1 hK
      _ = _ := by ring)
  have hH : SpinLpLe μH (2 * p) (Ez - Ee)
      (K ^ 2 * Real.sqrt (((h - m : ℕ) : ℝ) / Bend)) := by
    have hch' := hch.smul K
    rw [abs_of_nonneg hK, ← mul_assoc, ← pow_two] at hch'
    apply hch'.of_pointwise (hEz.sub
      ((measurable_harmonic 2).comp (measurable_subtype_coe.comp he)).stronglyMeasurable)
    intro q
    change _ ≤ ‖K • ((z q : Amb n) - e q)‖
    rw [norm_smul, Real.norm_of_nonneg hK]
    exact hLip _ _
  have hp2 : (1 : ℝ≥0) ≤ 2 * p :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_two.trans I.moment)
  have hnoise_pos : 0 ≤ spinNoise (b (l + m)) := by unfold spinNoise; positivity
  have hangle := (hFG2.neg.add hp2 hFz2 (by positivity) (by positivity)).add hp2
    hH (by positivity) (by positivity)
  have hangle' : SpinLpLe μH (2 * p) (G - Ee) (W * σ * spinNoise Bend) := by
    have heq : -(F - G) + (F - Ez) + (Ez - Ee) = G - Ee := by abel
    change SpinLpLe μH (2 * p) (-(F - G) + (F - Ez) + (Ez - Ee)) _ at hangle
    rw [heq] at hangle
    apply hangle.mono
    have hg : 0 < spinNoise Bend := SpinPredictionBounds.noise_pos hB
    have hg1 : spinNoise Bend ≤ 1 := by
      apply (sq_le_sq₀ hg.le zero_le_one).mp
      rw [SpinPredictionBounds.noise_sq hB]
      simpa using inv_le_one_of_one_le₀ I.strength.1
    have hInv : Bend⁻¹ ≤ spinNoise Bend := by
      rw [← SpinPredictionBounds.noise_sq hB, pow_two]
      exact mul_le_of_le_one_right hg.le hg1
    have hroot : Real.sqrt (((h - m : ℕ) : ℝ) / Bend) ≤ (K + 1) * σ * spinNoise Bend := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv, ← spinNoise]
      apply mul_le_mul_of_nonneg_right _ hg.le
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hr : ((h - m : ℕ) : ℝ) ≤ (K + 1) * σ := by nlinarith
      have hr' : 1 ≤ (K + 1) * σ := by nlinarith [I.large]
      exact hr.trans (by nlinarith)
    calc
      _ ≤ K * (8 / Bend) + K * (2 * spinNoise Bend) +
          K ^ 2 * ((K + 1) * σ * spinNoise Bend) := by
        gcongr
        · exact hnoise.2.2.1
        · exact hnoise.1
      _ ≤ _ := by
        have h₁ : 8 / Bend ≤ 8 * σ * spinNoise Bend := by
          rw [div_eq_mul_inv, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hInv.trans (le_mul_of_one_le_left hg.le hσ))
            (by norm_num : (0 : ℝ) ≤ 8)
        have h₂ : 2 * spinNoise Bend ≤ 2 * σ * spinNoise Bend := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hσ) hg.le]
        have hh₁ := mul_le_mul_of_nonneg_left h₁ hK
        have hh₂ := mul_le_mul_of_nonneg_left h₂ hK
        dsimp [W]
        linarith only [hh₁, hh₂]
  have hselect (q : X.LocHistory jEnd n) : ∃ a : ℝ, ∃ v : Sph n,
      0 ≤ a ∧ a ≤ 1 ∧ G q = a • harmonic 2 (v : Amb n) := by
    unfold G historyLinear spinPredLinear spinLinear
    exact linear_selected (z q) _
  refine (endpoint_moment (one_le_two.trans I.moment) (by have := I.dim; omega)
    hc hK hproj e z he hz F G hF hG hselect (8 * K / Bend) (W * σ * spinNoise Bend)
    (2 * K / Bend) (by positivity) (by dsimp [W]; unfold spinNoise; positivity)
    (by positivity) hFG' hangle' hrad').mono ?_
  have hQ : 1 / Bend ≤ σ ^ 2 / Bend :=
    div_le_div_of_nonneg_right (by nlinarith) hB.le
  have hsquare : (W * σ * spinNoise Bend) ^ 2 = W ^ 2 * (σ ^ 2 / Bend) := by
    rw [mul_pow, mul_pow, SpinPredictionBounds.noise_sq hB]
    ring
  rw [hsquare]
  calc
    _ ≤ ‖tensorMatrixCLM n‖ * (8 * K * (σ ^ 2 / Bend)) +
        K * (W ^ 2 * (σ ^ 2 / Bend) + 10 * K * (σ ^ 2 / Bend)) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (norm_nonneg (tensorMatrixCLM n))
        convert mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 8 * K) using 1; ring
      · apply mul_le_mul_of_nonneg_left _ hK
        apply add_le_add le_rfl
        convert mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 10 * K) using 1; ring
    _ = _ := by dsimp [A]; ring

include I in
theorem tensor_at_prefix (c : ℝ) (hc : 0 < c)
    (hmat : ∀ v : Sph n, tensorMatrix (harmonic 2 (v : Amb n)) =
      c • (Matrix.vecMulVec (v : Amb n) (v : Amb n) - (n : ℝ)⁻¹ • 1))
    (hproj : ∀ (e z v : Sph n) (a : ℝ), 0 ≤ a → a ≤ 1 →
      let G := a • harmonic 2 (v : Amb n)
      ‖tangentMatrix e * tensorMatrix G * tangentMatrix e + (c / n) • tangentMatrix e‖ ≤
        K * (‖G - harmonic 2 (e : Amb n)‖ ^ 2 + |inner ℝ G (harmonic 2 (z : Amb n)) - 1|))
    (hLip : ∀ e v : Sph n,
      ‖harmonic 2 (e : Amb n) - harmonic 2 (v : Amb n)‖ ≤ K * ‖(e : Amb n) - v‖)
    (y : X.Grp jEnd) :
    let σ := 1 + Real.log Bend
    let α := Bend / B l
    let W := 10 * K + K ^ 2 * (K + 1)
    let A := ‖tensorMatrixCLM n‖ * (8 * K) + K * (W ^ 2 + 10 * K)
    let Q := c⁻¹ * (‖tensorMatrixCLM n‖ * (132 * K ^ 2) + 2 * K * A +
      c * (K + 6 * K ^ 2))
    let S := Finset.univ.filter (fun x => X.liftAncestor gOrd l h x = y)
    SpinLpLe μH p (fun q =>
      let e := q ⟨jEnd, by omega⟩ y
      let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
        let v : Amb n := q ⟨l, by omega⟩ x
        Matrix.vecMulVec v v
      tangentMatrix e * M * tangentMatrix e -
        ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • tangentMatrix e)
      (Q * σ ^ 2 / Bend) := by
  intro σ α W A Q S
  have hK : 0 ≤ K := by have := I.large; linarith
  have hB : 0 < Bend := by linarith [I.strength.1]
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith [Real.log_nonneg I.strength.1]
  let m := h - ⌈Real.log Bend / Real.log L⌉₊
  have hm : m ≤ h := Nat.sub_le _ _
  have hshort : ((h - m : ℕ) : ℝ) ≤ K * σ :=
    (geometric_tail I.side I.strength.1 h).2.trans
      (mul_le_mul_of_nonneg_right I.logSide (by linarith))
  have hS : 0 < S.card := by
    have hh := ancestor_fibre_card (show 0 < L by have := I.side; omega) I.compat l h le_rfl y
    change (S.card : ℝ) = _ at hh
    have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by have := I.side; omega)
    have hp : 0 < (S.card : ℝ) := by rw [hh]; positivity
    exact_mod_cast hp
  let v := fun (x : X.Grp l) (q : X.LocHistory jEnd n) => q ⟨l, by omega⟩ x
  let e := fun q : X.LocHistory jEnd n => q ⟨jEnd, by omega⟩ y
  let F := fun x => historyTest D X h m ((X.per l).lift x)
  let a := fun x => D.amplitude m ((X.per l).lift x)
  have he : Measurable e := by dsimp [e]; fun_prop
  have hF x (hx : x ∈ S) := endpoint_budget I y m hm hshort c hc hproj hLip
    ((X.per l).lift x) (Finset.mem_filter.mp hx).2
  have hα : spinAmplitude n 2 (B l) Bend = α ^ ((n : ℝ) / ((n : ℝ) - 2)) := by
    rw [spinAmplitude, nu_two I.dim]
  have har x (_ : x ∈ S) : |a x - spinAmplitude n 2 (B l) Bend| ≤
      (K + 6 * K ^ 2) * (σ ^ 2 / Bend) := by
    refine (amp_endpoint I m hm _).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hB.le
    have hσ2 : σ ≤ σ ^ 2 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_left hshort (by positivity : 0 ≤ 6 * K)
    have h₂ := mul_le_mul_of_nonneg_left hσ2 (by positivity : 0 ≤ 6 * K ^ 2)
    have h₃ := mul_le_mul_of_nonneg_left (show 1 ≤ σ ^ 2 by nlinarith) hK
    nlinarith only [h₁, h₂, h₃]
  have herror := early_errors I y
  have herror' : SpinLpLe μH p
      (fun q => (S.card : ℝ)⁻¹ • ∑ x ∈ S, harmonic 2 (v x q : Amb n) -
        (S.card : ℝ)⁻¹ • ∑ x ∈ S, a x • F x q) (132 * K ^ 2 / Bend) := by
    convert herror using 1
    funext q
    simp only [m, a, F, v, Pi.sub_apply, SpinPredictionData.amplitude,
      Finset.prod_range_zero, one_smul]
    congr 2
    apply Finset.sum_congr rfl
    exact fun x _ => (historyTest_zero I.tests x q).symm
  obtain ⟨Ag, hr⟩ := I.regular
  let : IsProbabilityMeasure μH :=
    (LocHistoryMarginals.proof n I.dim gOrd Ag b β jEnd X I.compat hr).1
  have hFinal := projected_average (μ := μH) (p := p) (one_le_two.trans I.moment) S hS hc hmat
    (by have := I.dim; omega) e he v F a (spinAmplitude n 2 (B l) Bend)
    (2 * K) (132 * K ^ 2 / Bend) ((K + 6 * K ^ 2) * (σ ^ 2 / Bend))
    (A * (σ ^ 2 / Bend)) (by positivity) (by positivity) (by positivity) (by
      dsimp [A, W]; positivity) (fun x _ => amp_bound I m hm _) har hF herror'
  rw [hα] at hFinal
  apply hFinal.mono
  have hQ : 1 / Bend ≤ σ ^ 2 / Bend := div_le_div_of_nonneg_right (by nlinarith) hB.le
  calc
    _ ≤ c⁻¹ * (‖tensorMatrixCLM n‖ * (132 * K ^ 2 * (σ ^ 2 / Bend)) +
        2 * K * (A * (σ ^ 2 / Bend)) + c * ((K + 6 * K ^ 2) * (σ ^ 2 / Bend))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      apply add_le_add _ le_rfl
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg (tensorMatrixCLM n))
      convert mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 132 * K ^ 2) using 1; ring
    _ = _ := by dsimp [Q]; ring

end

end SigmaModel.CostAngleTensor




