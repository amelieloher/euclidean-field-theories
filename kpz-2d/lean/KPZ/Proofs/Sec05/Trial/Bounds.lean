module

public import KPZ.Statements.Sec05.Interval
import KPZ.Proofs.Sec05.Trial.Insertion
import KPZ.Proofs.Sec05.Trial.MultiplierBounds
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec05.Trial.Recursion
import KPZ.Proofs.Sec05.Trial.Spatial
import KPZ.Proofs.Sec05.Trial.Temporal

/-!
# Trial test bounds

Induction on the number of insertions in (5.14),
Step 1 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.Trial

private theorem cutoff_pos (α : ℕ → ℝ) (M j : ℕ) : 0 < trialCutoff α M j :=
  Real.exp_pos _

private theorem cutoff_le {α : ℕ → ℝ} {M j : ℕ} (hα : 3 ≤ α j) (hM : 1 ≤ M) :
    trialCutoff α M j ≤ 1 / 8 := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hαm : 3 ≤ α j * M := hα.trans (le_mul_of_one_le_right (by linarith) hm)
  calc
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1 ^ 3)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    _ ≤ 1 / 8 := by
      have h := Real.add_one_le_exp 1
      have h' : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h₈ : (8 : ℝ) ≤ Real.exp 1 ^ 3 :=
        (show (8 : ℝ) = 2^3 by norm_num).trans_le h'
      simpa only [one_div] using (inv_le_inv₀ (by positivity : 0 < Real.exp 1 ^ 3)
        (by norm_num : (0 : ℝ) < 8)).mpr h₈

private theorem cutoff_inv_sq (α : ℕ → ℝ) (M j : ℕ) :
    ((trialCutoff α M j)^2)⁻¹ = Real.exp (2 * α j * M) := by
  rw [trialCutoff, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  norm_num
  ring

private theorem poly_le_exp (M j : ℕ) (hM : 1 ≤ M) :
    (1+(M:ℝ))^j ≤ 2^j * (j.factorial : ℝ) * Real.exp M := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  calc
    _ ≤ (2*(M:ℝ))^j := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 2^j * (M:ℝ)^j := mul_pow _ _ _
    _ ≤ 2^j * (j.factorial * Real.exp M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm (j.factorial : ℝ)]
      exact (div_le_iff₀ (by positivity : 0 < (j.factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp (M : ℝ) (Nat.cast_nonneg M) j)
    _ = _ := by ring

private theorem min_pair_le {a b k u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    min (k*u/a) (96*u/b) ≤ 2 * max k 96 * u * (a+b)⁻¹ := by
  let L := max k 96
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 96).trans (le_max_right _ _)
  have he : 2 * L * u * (a+b)⁻¹ = (L*u) / ((a+b)/2) := by
    field_simp [show a+b ≠ 0 from (add_pos ha hb).ne']
  change _ ≤ 2 * L * u * (a+b)⁻¹
  rw [he]
  by_cases h : a ≤ b
  · exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right k 96) hu) hb.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hL hu) (by positivity) (by linarith)))
  · exact (min_le_left _ _).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left k 96) hu) ha.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hL hu) (by positivity) (by linarith)))

private theorem time_range {l : ℝ≥0∞} {s τ : ℝ} (hs : s = 1 ∨ l = 1 ∧ 1 ≤ s)
    (hτ : τ ≤ 1) : 1 ≤ s ∧ (s+τ ≤ 4 ∨ l = 1) := by
  rcases hs with rfl | ⟨hl,hs⟩
  · exact ⟨le_rfl, Or.inl (by linarith)⟩
  · exact ⟨hs, Or.inr hl⟩

private theorem bounds_at_order (η : Mollifier) (n : ℕ) (α : ℕ → ℝ)
    (hα : ∀ j, 3 ≤ α j) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ j : ℕ, ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      ∀ {d v : ℝ} {l : ℝ≥0∞} {M : ℕ} {s : ℝ} {f : (Fin n → Plane) → ℝ},
        WeakCoupling η u₀ d v → 1 ≤ l → l < ⊤ → 1 ≤ M →
        (s = 1 ∨ l = 1 ∧ 1 ≤ s) → f ∈ unitTests l n → ∀ c : ℕ,
          let u := referenceCoupling η d v
          let F (τ : ℝ) := trialTest η d v l s (trialCutoff α M) f j τ c
          (∀ τ ∈ Icc (0 : ℝ) 1, ∀ X, |F τ X| ≤ B * u^j * (1+(M:ℝ))^j) ∧
          ∀ τ ∈ Ioc (0 : ℝ) 1, ContDiff ℝ 1 (F τ) ∧
            starNorm l (F τ) ≤ ENNReal.ofReal
              (L * u^j * Real.exp ((if j = 0 then 0 else 2 * α (j-1) + 1) * M) *
                (1 + (Real.sqrt τ)⁻¹)) := by
  obtain ⟨u₀,K,hu₀,hK,hmul⟩ := multiplier_bounds η
  obtain ⟨C,hC,hsp⟩ := transfer_spatial
  refine ⟨u₀,hu₀,?_⟩
  intro j
  induction j with
  | zero =>
    refine ⟨1,1+n*(C*n),zero_le_one,(by positivity),?_⟩
    intro d v l M s f _ hl hlt _ hs hf c
    have hl₀ := zero_lt_one.trans_le hl
    have hs₀ : 0 < s := zero_lt_one.trans_le (time_range hs (τ := 0) zero_le_one).1
    change (∀ τ ∈ Icc (0:ℝ) 1, ∀ X, |trialTest η d v l s (trialCutoff α M) f 0 τ c X| ≤ _) ∧ _
    constructor
    · intro τ _ X
      by_cases hc : c = 0
      · simpa only [trialTest, ite_eq_left hc, pow_zero, mul_one] using
          transfer_sup hl₀ hlt hs₀ hf.1 hf.2.2 X
      · simp only [trialTest, ite_eq_right hc, Pi.zero_apply, abs_zero, pow_zero, mul_one, zero_le_one]
    · intro τ hτ
      obtain ⟨hs₁, ht⟩ := time_range hs hτ.2
      have hst : s < s+τ := lt_add_of_pos_right _ hτ.1
      have ht₁ : s+τ ≤ s+1 := by linarith [hτ.2]
      by_cases hc : c = 0
      · simp only [trialTest, ite_eq_left hc, pow_zero, ite_true, zero_mul, Real.exp_zero, mul_one]
        obtain ⟨hc₁, hd⟩ := hsp hl hlt hs₁ hst ht₁ ht hf.1 hf.2.2
        refine ⟨hc₁,?_⟩
        let R := (Real.sqrt τ)⁻¹
        have hR : 0 ≤ R := by positivity
        have hd₁ (z : Fin n → Plane) :
            ‖fderiv ℝ (freeTransfer l s (s+τ) f) z‖ ≤ (C*n*(1+R)) *
              (1+∑ i, torusNorm l (z i)) := by
          have h := hd z
          rw [add_sub_cancel_left] at h
          have hZ : 0 ≤ ∑ i, torusNorm l (z i) := Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg
          dsimp only [R]
          have hb := mul_nonneg hZ hR
          nlinarith only [h, mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n)) hb]
        refine (starNorm_upper zero_le_one (by positivity) (transfer_sup hl₀ hlt hs₀ hf.1 hf.2.2)
          hd₁).trans (ENNReal.ofReal_le_ofReal ?_)
        dsimp only [R]
        nlinarith only [hR]
      · simp only [trialTest, ite_eq_right hc, pow_zero, ite_true, zero_mul, Real.exp_zero, mul_one]
        refine ⟨contDiff_const,?_⟩
        have hzero := starNorm_upper (n := n) (l := l) (f := 0) (B := 0) (L := 0)
          le_rfl le_rfl (by simp) (by simp)
        exact hzero.trans (by simp)
  | succ j ih =>
    obtain ⟨B,L,hB,_hL,hprev⟩ := ih
    let m := n+2*j
    let a := α j
    let P := insertionConstant m * B * (m+2)^2 * (2*max K 96)
    let S := insertionConstant m * B * K
    let B' := P*(1+2*a)
    let L' := (1+(m+2)*(3*C*(m+2))) * S * 2^j * j.factorial
    have ha : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 3).trans (hα j)
    have hI := insertionConstant_nonneg m
    have hmax : 0 ≤ max K 96 := hK.trans (le_max_left _ _)
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hS : 0 ≤ S := by dsimp [S]; positivity
    refine ⟨B',L',(by dsimp [B']; positivity),(by dsimp [L']; positivity),?_⟩
    intro d v l M s f hw hl hlt hM hs hf c
    let u := referenceCoupling η d v
    let D := trialCutoff α M
    let E := D j
    let W := periodize l (referenceMultiplier η d v E)
    let f₀ := trialTest η d v l s D f j
    let f₁ (r : ℝ) := insertion W (f₀ r) c
    let b := B * u^j * (1+(M:ℝ))^j
    let b₁ := S * u^(j+1) * (1+(M:ℝ))^j * Real.exp (2*a*M)
    let b₂ := P * u^(j+1) * (1+(M:ℝ))^j
    have hu : 0 < u := hw.coupling_pos
    have hE : 0 < E := cutoff_pos α M j
    have hE₁ : E ≤ 1/8 := cutoff_le (hα j) hM
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hb₁ : 0 ≤ b₁ := by dsimp [b₁]; positivity
    have hb₂ : 0 ≤ b₂ := by dsimp [b₂]; positivity
    have hl₀ := zero_lt_one.trans_le hl
    obtain ⟨hW,hmass⟩ := hmul hw hE hE₁ hl hlt
    have hWm : Measurable W := (continuous_multiplier η hw.d_pos hE hl₀ hlt).measurable
    have hf₀ (b : ℕ) : Measurable (fun p : ℝ × (Fin m → Plane) => f₀ p.1 b p.2) :=
      trial_measurable η hw.d_pos hl₀ hlt s D (cutoff_pos α M) hf.1 j b
    have hf₁ : Measurable (Function.uncurry f₁) := measurable_insertion_param hWm hf₀ c
    have hprev' {r : ℝ} (hr : r ∈ Icc 0 1) (k : ℕ) (X : Fin m → Plane) : |f₀ r k X| ≤ b :=
      (hprev hw hl hlt hM hs hf k).1 r hr X
    have hinput {r : ℝ} (hr : r ∈ Icc 0 1) (X : Fin (m+2) → Plane) : |f₁ r X| ≤ b₁ := by
      refine (insertion_sup hb (by positivity : 0 ≤ K*u/E^2) (fun k Y => hprev' hr k Y)
        (fun Y => (abs_of_nonneg ((hW Y).1)).trans_le (hW Y).2) X).trans_eq ?_
      dsimp only [b₁, b, S, E, D, a]
      rw [div_eq_mul_inv, cutoff_inv_sq, pow_succ]
      ring
    let G (τ r : ℝ) := freeTransfer l (s+r) (s+τ) (f₁ r)
    have hG (τ : ℝ) (z : Fin (m+2) → Plane) : Measurable (G τ · z) :=
      (measurable_freeTransfer_param l (r := fun r => s+r) (t := fun _ => s+τ)
        (measurable_id.const_add s) measurable_const hf₁).comp
          (measurable_id.prodMk measurable_const)
    have hgap {τ r : ℝ} (hτ : τ ≤ 1) (hr : r ∈ Ioo 0 τ) :
        1 ≤ s+r ∧ s+r < s+τ ∧ s+τ ≤ s+r+1 ∧ (s+τ ≤ 4 ∨ l=1) := by
      obtain ⟨hs₁,ht⟩ := time_range hs hτ
      exact ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hr.1],ht⟩
    have hGsup {τ r : ℝ} (hτ : τ ≤ 1) (hr : r ∈ Ioo 0 τ) (z : Fin (m+2) → Plane) :
        |G τ r z| ≤ b₁ :=
      transfer_sup hl₀ hlt (zero_lt_one.trans_le (hgap hτ hr).1)
        (Measurable.of_uncurry_left hf₁) (hinput ⟨hr.1.le,hr.2.le.trans hτ⟩) z
    constructor
    · intro τ hτ z
      change |∫ r in (0 : ℝ)..τ, G τ r z| ≤ _
      have ht (r : ℝ) (hr : r ∈ Ioo 0 τ) (X : Fin (m+2) → Plane) :
          |G τ r X| ≤ b₂ * (E^2+τ-r)⁻¹ := by
        obtain ⟨h₁,h₂,h₃,_⟩ := hgap hτ.2 hr
        have hFm (k : ℕ) : Measurable (f₀ r k) :=
          Measurable.of_uncurry_left (f := fun r => f₀ r k) (hf₀ k)
        have h := transfer_insertion_bound hl hlt h₁ h₂ h₃ hWm hFm c hb
          (by positivity : 0 ≤ K*u/E^2) hu.le (hprev' ⟨hr.1.le, hr.2.le.trans hτ.2⟩) hW hmass X
        have hdiff : s+τ-(s+r) = τ-r := by ring
        rw [hdiff] at h
        refine h.trans ((mul_le_mul_of_nonneg_left (min_pair_le (pow_pos hE _) (sub_pos.mpr hr.2) hu.le)
          (by positivity)).trans_eq ?_)
        dsimp only [b₂, P, b]
        rw [pow_succ, show E^2+(τ-r) = E^2+τ-r by ring]
        ring
      refine (duhamel_sup (hG τ) hτ.1 hτ.2 ha (Nat.cast_nonneg _) hb₂ ht z).trans ?_
      have hαM : 1+2*a*(M:ℝ) ≤ (1+2*a)*(1+(M:ℝ)) := by
        nlinarith only [ha, Nat.cast_nonneg (α := ℝ) M]
      refine (mul_le_mul_of_nonneg_left hαM hb₂).trans_eq ?_
      dsimp only [b₂,B']
      rw [pow_succ (1+(M:ℝ))]
      ring
    · intro τ hτ
      have hc (r : ℝ) (hr : r ∈ Ioo 0 τ) := by
        obtain ⟨h₁,h₂,h₃,h₄⟩ := hgap hτ.2 hr
        exact hsp hl hlt h₁ h₂ h₃ h₄ (Measurable.of_uncurry_left hf₁)
          (hinput ⟨hr.1.le,hr.2.le.trans hτ.2⟩)
      have hd (r : ℝ) (hr : r ∈ Ioo 0 τ) (z : Fin (m+2) → Plane) :
          ‖fderiv ℝ (G τ r) z‖ ≤ C*(m+2)*b₁ *
            (1+(∑ i, torusNorm l (z i))+(Real.sqrt (τ-r))⁻¹) := by
        have h := (hc r hr).2 z
        rwa [show s+τ-(s+r) = τ-r by ring, Nat.cast_add, Nat.cast_ofNat] at h
      have hK₁ : 0 ≤ C*(m+2)*b₁ := by positivity
      obtain ⟨hcd,hderiv⟩ := duhamel_spatial (hG τ) hτ.1 hτ.2 hK₁
        (fun r hr => hGsup hτ.2 hr) (fun r hr => (hc r hr).1) hd
      change ContDiff ℝ 1 (fun z => ∫ r in (0:ℝ)..τ, G τ r z) ∧ _
      refine ⟨hcd,?_⟩
      have hsup (z : Fin (m+2) → Plane) : |∫ r in (0 : ℝ)..τ, G τ r z| ≤ b₁ := by
        rw [intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
        have hm := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := τ))
        have hi : IntegrableOn (G τ · z) (Ioo 0 τ) :=
          (integrable_const b₁).mono' (hG τ z).aestronglyMeasurable
            (hm.mono fun r hr => (Real.norm_eq_abs _).symm ▸ hGsup hτ.2 hr z)
        refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm (integrable_const _)
          (hm.mono fun r hr => (Real.norm_eq_abs _).symm ▸ hGsup hτ.2 hr z)).trans ?_)
        rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hτ.1.le, smul_eq_mul]
        exact mul_le_of_le_one_left hb₁ hτ.2
      refine (starNorm_upper hb₁ (by positivity) hsup hderiv).trans (ENNReal.ofReal_le_ofReal ?_)
      have hbase : b₁ ≤ S * u^(j+1) * (2^j * j.factorial) * Real.exp ((2*a+1)*M) := by
        calc
          _ ≤ S * u^(j+1) * (2^j * j.factorial * Real.exp M) * Real.exp (2*a*M) := by
            dsimp only [b₁]
            gcongr
            exact poly_le_exp M j hM
          _ = _ := by rw [show (2*a+1)*(M:ℝ) = M+2*a*M by ring, Real.exp_add]; ring
      change b₁ + ((m+2 : ℕ) : ℝ) * (3*(C*(m+2)*b₁)) ≤
        L' * u^(j+1) * Real.exp ((if j+1=0 then 0 else 2 * α (j+1-1) + 1) * M) *
          (1+(Real.sqrt τ)⁻¹)
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hfactor : 0 ≤ 1+(m+2)*(3*C*(m+2)) := by positivity
      calc
        _ = (1+(m+2)*(3*C*(m+2)))*b₁ := by push_cast; ring
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left hbase hfactor).trans ?_
          dsimp only [L', a]
          rw [show (1+(m+2)*(3*C*(m+2))) *
            (S*u^(j+1)*(2^j*j.factorial)*Real.exp ((2*α j+1)*M)) =
            ((1+(m+2)*(3*C*(m+2)))*S*2^j*j.factorial)*u^(j+1)*
              Real.exp ((2*α j+1)*M) by ring]
          exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

end KPZ.Trial

namespace KPZ

open Trial

/-- Step 1 of Proposition 5.15. -/
public theorem trialBounds : TrialBounds.Stmt := by
  classical
  intro η J n α hα hmono
  obtain ⟨u₀,hu₀,h⟩ := bounds_at_order η n α
    (fun j => hα.trans (hmono.monotone (Nat.zero_le j)))
  choose B L hB hL h using h
  let S := Finset.range (J+1)
  let C := ∑ j ∈ S, (B j + L j)
  refine ⟨u₀,C,hu₀,?_⟩
  intro d v hw l hl hlt M hM s hs f hf j c hj
  have hmem : j ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hC : B j + L j ≤ C :=
    Finset.single_le_sum (fun k _ => add_nonneg (hB k) (hL k)) hmem
  have hBC : B j ≤ C := (le_add_of_nonneg_right (hL j)).trans hC
  have hLC : L j ≤ C := (le_add_of_nonneg_left (hB j)).trans hC
  have hu := hw.coupling_pos
  obtain ⟨hb,hd⟩ := h j hw hl hlt hM hs hf c
  refine ⟨trial_measurable η hw.d_pos (zero_lt_one.trans_le hl) hlt s (trialCutoff α M)
    (cutoff_pos α M) hf.1 j c, fun τ hτ => ⟨trial_periodic η d v l s (trialCutoff α M) hf.2.1 j c τ,
      fun X => (hb τ hτ X).trans (by gcongr)⟩, fun τ hτ => ?_⟩
  obtain ⟨hc,hn⟩ := hd τ hτ
  exact ⟨hc,hn.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

end KPZ
