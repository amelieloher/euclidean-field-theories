module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Local
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Inputs
public import SigmaModel.Proofs.FieldLimit.ValueApprox.LevelZero

/-! FieldShortRefinement, L8125–L8136. Recover the time accuracy and energy
bound from the chosen stiffness and the three transferred moments. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal Matrix

private theorem coeff_le {n : ℕ} (hn : 3 ≤ n) {b B : ℝ} (hB : 1 ≤ B) (hb : B ≤ b) :
    Real.sqrt b * (b / B) ^ (((n : ℝ) - 2)⁻¹ / 2) ≤ b := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hratio : 1 ≤ b / B := (one_le_div (by linarith)).mpr hb
  have hexp : ((n : ℝ)-2)⁻¹ / 2 ≤ 1 / 2 := by
    linarith [inv_le_one_of_one_le₀ (show 1 ≤ (n : ℝ)-2 by linarith)]
  calc
    _ ≤ Real.sqrt b * (b/B)^(1/2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hratio hexp)
        (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt b * b^(1/2 : ℝ) := by
      gcongr
      exact div_le_self (by linarith) hB
    _ = b := by rw [← Real.sqrt_eq_rpow, ← pow_two, Real.sq_sqrt (by linarith)]

private theorem inv_stiffness {B b δ : ℝ} (hB : 1 ≤ B) (hb : B ≤ b)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (h : 4 * B / Real.sqrt δ ≤ b) :
    b⁻¹ ≤ δ ^ (1 / 4 : ℝ) := by
  have hb' : 0 < b := by linarith
  have hs := Real.sqrt_pos.mpr hδ
  have hprod := (div_le_iff₀ hs).mp h
  have h1 : b⁻¹ ≤ Real.sqrt δ := by
    apply (inv_le_iff_one_le_mul₀ hb').mpr
    nlinarith
  refine h1.trans ?_
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by norm_num)

/-- The analytic conclusion of L8125–L8136, once the scale and local
cell moments have been supplied. -/
theorem finish_refinement (hw : FieldRefinedWeights.Stmt) {n L : ℕ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) :
    ∃ K K' : ℝ, 0 < K ∧ 0 < K' ∧
    ∀ {R : ℕ} [NeZero R] {β r B p C D E J δ : ℝ}
    {S : ℕ → ℝ} {i j k : ℕ} {f : E2 → ℝ} {A V α : ℝ},
    3 ≤ R → 0 < β → 1 ≤ r → 1 ≤ B → 2 ≤ p → 0 < C →
    0 ≤ D → 0 ≤ E → 0 ≤ J → 0 < δ → δ ≤ 1 →
    S 0 = β → B ≤ S k → i ≤ j → j ≤ k →
    (∀ l ≤ k, IsRemaining n β ((L : ℝ)^l) (S l)) →
    4 * B / Real.sqrt δ ≤ S i →
    S i ≤ (4 + 2 * stiffGamma n L) * B / Real.sqrt δ →
    (L : ℝ)^j / r ≤ (S i)⁻¹^3 → 2 * (A*r + (L : ℝ)^i) < R →
    0 < A → IsFieldBV f A V → 1 / 2 ≤ α →
    ∀ y : (MobOffset (L^i) → Amb n) → Amb n, ContDiff ℝ (⊤ : ℕ∞) y →
    CellBounds n R (L^i) (L^(j-i)) β p (S i) (mobAmplitude n β (S i)) α y D E J →
    (∀ l, 1 ≤ l → l ≤ i →
        eLpNorm (fun q => fieldLevelAverage L β r B S (l-1) f q -
          fieldLevelAverage L β r B S l f q) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (C * (S (l-1) / S k)^(((n : ℝ)-2)⁻¹/2)) *
          ENNReal.ofReal ((L : ℝ)^l / r * V)) →
    ∃ G : (Site R R → Amb n) → Amb n, ContDiff ℝ (⊤ : ℕ∞) G ∧
      eLpNorm (fun q => fieldSpinValue β r B f q - G (ambient q))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal ((K*C + E + K'*D) * δ^(1/4 : ℝ)) * fieldBVSize f V ∧
      eLpNorm (fun q => (fieldGamma (pointTime β r) G G q).trace)
        (ENNReal.ofReal (p/2)) (torusLaw β R R n) ≤
          ENNReal.ofReal (4 * J^2 * (4 + 2 * stiffGamma n L) / Real.sqrt δ) *
            fieldBVSize f V ^ 2 := by
  obtain ⟨K, hK, htail⟩ := split_tail hn hL
  obtain ⟨K', hK', hval⟩ := approx_value hw
  refine ⟨K, K', hK, hK', ?_⟩
  intro R _ β r B p C D E J δ S i j k f A V α hR hβ hr hB hp hC hD hE hJ hδ
    hδ₁ hS0 hBk hij hjk hS htarget htarget' hdec hfit hA hf hα y hy hcell hsplit
  let b := S i
  let s := L^i
  let d := L^(j-i)
  let c := Real.sqrt b * (b/B)^(((n : ℝ)-2)⁻¹/2)
  have hik := hij.trans hjk
  have hbB : B ≤ b := hBk.trans
    (SpinPredictionBounds.remaining_anti hn hL (hS i hik) (hS k le_rfl) hik)
  have hb : 1 ≤ b := hB.trans hbB
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c ≤ b := coeff_le hn hB hbB
  have hbδ := inv_stiffness hB hbB hδ hδ₁ htarget
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hsR : s ≤ R := by
    have h : 0 ≤ A*r := by positivity
    exact_mod_cast (show (s : ℝ) ≤ R by
      dsimp [s]; push_cast; nlinarith)
  let G := smoothApprox (R := R) hf (by linarith : 0 < r) hs c α y
  refine ⟨G, smoothApprox_smooth hf (by linarith) hs c α hy, ?_, ?_⟩
  · have hbase := FieldLevelZero.proof.2 n L R hn hR β r B hβ (by linarith)
      (by linarith) S hS0 f A V hf
    have htail' := htail (i := i) (k := k) (S := S) (f := f) (R := R)
      (β := β) (B := B) (r := r) (p := p) (V := V) (C := C)
      (by linarith) hp hC hf.2.2.2.1 hik (hB.trans hBk) hS hsplit
    simp_rw [hbase] at htail'
    have hv := hval (R := R) (s := s) (d := d) (β := β) (p := p) (r := r)
      (c := c) (α := α) (Z := mobAmplitude n β b) (D := D) (E := E / b^4)
      hf (by linarith) hs hd hsR (by linarith) hc hD (by positivity)
      y hy.continuous hcell.error hcell.average
    have hco := FieldLevelZero.proof.1 n hn β B b hβ (by linarith) (by linarith)
    have hval' : eLpNorm (fun q => fieldLevelAverage L β r B S i f q - G (ambient q))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (c * (E / b^4)) * eLpNorm f 1 volume +
          ENNReal.ofReal (K' * c * ((s*d : ℕ)/r) * V * D) := by
      unfold fieldLevelAverage
      rw [hco]
      simpa only [G, s, Nat.cast_pow, b, c] using hv
    have he : (fun q => fieldSpinValue β r B f q - G (ambient q)) =
        (fun q => fieldSpinValue β r B f q - fieldLevelAverage L β r B S i f q) +
        (fun q => fieldLevelAverage L β r B S i f q - G (ambient q)) := by
      funext q
      simp only [Pi.add_apply]
      abel
    rw [he]
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by linarith))).trans
      ((add_le_add htail' hval').trans ?_)
    have hsd : s*d = L^j := by dsimp [s,d]; rw [← pow_add, Nat.add_sub_of_le hij]
    have hsdec : (L : ℝ)^i/r ≤ b⁻¹^3 := by
      exact (div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hij)
        (by linarith)).trans hdec
    have hdec' : ((s*d : ℕ) : ℝ)/r ≤ b⁻¹^3 := by rw [hsd, Nat.cast_pow]; exact hdec
    have hb₀ : 0 < b := by linarith
    have hbinv : 0 ≤ b⁻¹ := by positivity
    have hbpow : b * b⁻¹^3 ≤ b⁻¹ := by
      have hh : b * b⁻¹^3 = b⁻¹^2 := by field_simp
      rw [hh, pow_two]
      exact mul_le_of_le_one_right hbinv (inv_le_one_of_one_le₀ hb)
    have hrad : c * (E / b^4) ≤ E * δ^(1/4 : ℝ) := by
      calc
        _ ≤ b * (E / b^4) := mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = E * b⁻¹^3 := by field_simp
        _ ≤ E * b⁻¹ := by
          gcongr
          simpa only [pow_one] using pow_le_pow_of_le_one hbinv
            (inv_le_one_of_one_le₀ hb) (show 1 ≤ (3 : ℕ) by norm_num)
        _ ≤ _ := by gcongr
    have hV := hf.2.2.2.1
    have hsizeV : ENNReal.ofReal V ≤ fieldBVSize f V := by
      unfold fieldBVSize
      exact le_add_left le_rfl
    have hsize1 : eLpNorm f 1 volume ≤ fieldBVSize f V := by
      unfold fieldBVSize
      exact le_add_right (le_add_right le_rfl)
    have ht : K*C*b*((L : ℝ)^i/r)*V ≤ K*C*δ^(1/4 : ℝ)*V := by
      have h := (mul_le_mul_of_nonneg_left hsdec (by positivity : 0 ≤ b)).trans
        (hbpow.trans hbδ)
      rw [mul_assoc (K*C)]
      gcongr
    have hvalb : K'*c*((s*d : ℕ)/r)*V*D ≤ K'*D*δ^(1/4 : ℝ)*V := by
      have h := (mul_le_mul hc' hdec' (by positivity) hb₀.le).trans (hbpow.trans hbδ)
      calc
        _ = K'*D*(c*((s*d : ℕ)/r))*V := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ ENNReal.ofReal (K*C*δ^(1/4 : ℝ)) * fieldBVSize f V +
          (ENNReal.ofReal (E*δ^(1/4 : ℝ)) * fieldBVSize f V +
            ENNReal.ofReal (K'*D*δ^(1/4 : ℝ)) * fieldBVSize f V) := by
        apply add_le_add
        · exact (ENNReal.ofReal_le_ofReal ht).trans (by
            rw [ENNReal.ofReal_mul (by positivity)]
            gcongr)
        · apply add_le_add
          · exact mul_le_mul' (ENNReal.ofReal_le_ofReal hrad) hsize1
          · exact (ENNReal.ofReal_le_ofReal hvalb).trans (by
              rw [ENNReal.ofReal_mul (by positivity)]; gcongr)
      _ = _ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring_nf
  · have henergy := approx_energy (p := p/2) (b := b) (B := B) (β := β) (J := J)
      (r := r) (R := R) (c := c) (α := α)
      hf (by linarith) hs (by dsimp [s]; push_cast; exact hfit) hβ (by linarith)
      (by linarith) hα hJ (by linarith) (show c = _ from rfl) hy
      (fun a => by rw [show 2*(p/2) = p by ring]; exact hcell.gram a)
    apply henergy.trans
    have hratio := ratio_bound hn (by linarith) hbB htarget'
    have hsize : eLpNorm f 2 volume ≤ fieldBVSize f V := by
      unfold fieldBVSize
      exact le_add_right (le_add_left le_rfl)
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      rw [mul_div_assoc]
      gcongr
    · gcongr

end SigmaModel.FieldShortRefinementAux
