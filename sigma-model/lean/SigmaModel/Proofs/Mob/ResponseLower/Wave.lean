module

public import SigmaModel.Statements.Mob.Response
public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Proofs.Mob.ResponseLower.Homogeneity
public import SigmaModel.Proofs.Mob.ResponseLower.Packing
public import SigmaModel.Proofs.Mob.ResponseLower.Isotropy
public import SigmaModel.Proofs.Mass.Trial.IntegralNorm

/-! Applying response superadditivity to the packed spin-wave tests, L5635–L5649. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobResponseLowerProof

noncomputable section

private def waveCoeff {R : ℕ} [NeZero R] (n : ℕ) (k x : Site R R) : ℂ :=
  ((Real.sqrt ((n : ℝ)/((n : ℝ)-1))/R : ℝ) : ℂ) *
    ZMod.stdAddChar (k.1*x.1+k.2*x.2)

private def waveLocal {R n : ℕ} [NeZero R] (hn : 0 < n)
    (Q : Finset (Site R R)) (k : Site R R) : LocalFun (Site R R) n where
  sites := Q
  toFun q := ∑ x : Q, waveCoeff n k x * ((q x ⟨0, hn⟩ : ℝ) : ℂ)
  smooth := by
    apply ContDiff.sum
    intro x _
    exact contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).contDiff.comp
          (contDiff_apply ℝ (Amb n) x)))

private theorem waveLocal_val {R n : ℕ} [NeZero R] (hn : 0 < n)
    (Q : Finset (Site R R)) (k : Site R R) (q : Config (Site R R) n) :
    (waveLocal hn Q k).val q =
      ∑ x ∈ Q, waveCoeff n k x * (firstCoord (q x : Amb n) : ℂ) := by
  rw [← Finset.sum_attach Q (fun x => waveCoeff n k x * (firstCoord (q x : Amb n) : ℂ)),
    ← Finset.univ_eq_attach]
  simp [waveLocal, LocalFun.val, firstCoord, hn]

private theorem waveLocal_full {R n : ℕ} [NeZero R] (hn : 0 < n) (k : Site R R) :
    (waveLocal hn Finset.univ k).val = spinWave k := by
  funext q
  rw [waveLocal_val, spinWave, Finset.mul_sum]
  simp only [waveCoeff, mul_assoc]

private theorem waveLocal_difference {R n : ℕ} [NeZero R] (hn : 0 < n)
    (Q : Finset (Site R R)) (k : Site R R) (q q' : Config (Site R R) n)
    (h : ∀ x ∉ Q, q x = q' x) :
    (waveLocal hn Finset.univ k).val q - (waveLocal hn Q k).val q =
      (waveLocal hn Finset.univ k).val q' - (waveLocal hn Q k).val q' := by
  classical
  simp only [waveLocal_val]
  rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ Q),
    ← Finset.sum_sdiff_eq_sub (Finset.subset_univ Q)]
  exact Finset.sum_congr rfl fun x hx => by rw [h x (Finset.mem_sdiff.mp hx).2]

private def boxFactor (n R s : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ)/((n : ℝ)-1)) * s / R

private theorem boxFactor_sq {n R s : ℕ} (hn : 3 ≤ n) :
    (boxFactor n R s)^2 = ((n : ℝ)/((n : ℝ)-1))*((s : ℝ)/R)^2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold boxFactor
  rw [div_pow, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) (by linarith))]
  ring

private theorem waveLocal_glue {R n : ℕ} [NeZero R] (hn : 0 < n)
    {s : ℕ} (hs : 0 < s) (Q : Finset (Site R R)) (k : Site R R)
    (η : Config (Site R R) n) :
    (fun q => (waveLocal hn Q k).val (glue Q q η)) =
      fun q => (boxFactor n R s : ℂ) * mobTrialWave Q (mobWaveProfile k s) q := by
  funext q
  unfold waveLocal LocalFun.val mobTrialWave
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [glue_of_mem q η x.property, firstCoord, hn, dite_true,
    waveCoeff, mobWaveProfile, boxFactor]
  push_cast
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  field_simp

private theorem mean_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : Measurable E) (hn : eLpNorm E 2 μ ≤ ENNReal.ofReal δ)
    (hp : ∀ᵐ q ∂μ, 0 ≤ E q) :
    Integrable E μ ∧ (∫ q, E q ∂μ) ≤ δ := by
  have hLp : MemLp E 2 μ := hn.trans_lt ENNReal.ofReal_lt_top
  have h := MassTrial.integral_norm_le_of_eLpNorm_two hδ hm.aestronglyMeasurable hn
  refine ⟨hLp.integrable (by norm_num), ?_⟩
  exact (integral_congr_ae (hp.mono fun q hq => (Real.norm_of_nonneg hq).symm)).trans_le h

/-- A local lower bound with a measurable L² error integrates to the response of
the correspondingly normalized restriction of the full wave. -/
private theorem integrate_box {R n s : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : 0 < s)
    (β z θ δ u : ℝ) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (a k : Site R R)
    (hlocal : MobExteriorBound (n := n) β (square a s) 2 δ fun η E =>
      let e := mobRightDir a s η
      θ*(‖Matrix.toEuclideanLin (mobTrialRotation e) e‖^2/(1+u)-E) ≤
        responseMin (condLaw β (square a s) η) (mobTrialWave (square a s)
          (mobWaveProfile k s)) z)
    (hint : Integrable (fun η => responseMin (condLaw β (square a s) η)
      (fun q => (waveLocal (by omega : 0 < n) (square a s) k).val
        (glue (square a s) q η)) z) (torusLaw β R R n)) :
    (boxFactor n R s)^2 * (θ * ((((n : ℝ)-1)/n)/(1+u)-δ)) ≤
      ∫ η, responseMin (condLaw β (square a s) η)
        (fun q => (waveLocal (by omega : 0 < n) (square a s) k).val
          (glue (square a s) q η)) z ∂torusLaw β R R n := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (show 0 < n by omega) β R R
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let c := boxFactor n R s
  have hc : 0 < c := by
    dsimp [c, boxFactor]
    exact div_pos (mul_pos (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith)))
      (by exact_mod_cast hs)) (by exact_mod_cast (NeZero.pos R))
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  obtain ⟨E, hEm, _, hEn, hEa⟩ := hlocal
  have hEn' : eLpNorm E 2 μ ≤ ENNReal.ofReal δ := by simpa using hEn
  obtain ⟨hEi, hEint⟩ := mean_error hδ hEm hEn' (hEa.mono fun _ h => h.1)
  let S := square (a + ((s : ZMod R), 0)) s
  have hS : S.Nonempty := by
    exact ⟨_, CostTuples.mem_square_coords.mpr ⟨0, hs, 0, hs, rfl⟩⟩
  let f := fun q : Config (Site R R) n =>
    ‖Matrix.toEuclideanLin (mobTrialRotation (mobRightDir a s q)) (mobRightDir a s q)‖^2
  obtain ⟨hfi, hf⟩ := rotation_average (by omega : 2 ≤ n) β S hS
  change Integrable f μ at hfi
  change (∫ q, f q ∂μ) = _ at hf
  have hlow : ∀ᵐ η ∂μ, c^2*(θ*(f η/(1+u)-E η)) ≤
      responseMin (condLaw β (square a s) η)
        (fun q => (waveLocal (by omega : 0 < n) (square a s) k).val
          (glue (square a s) q η)) z := by
    filter_upwards [hEa] with η hη
    rw [waveLocal_glue (by omega) hs, responseMin_smul _ _ z hc',
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left hη.2 (sq_nonneg c)
  have hi := integral_mono_ae
    (((hfi.div_const (1+u)).sub hEi).const_mul θ |>.const_mul (c^2)) hint hlow
  rw [integral_const_mul, integral_const_mul] at hi
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hfi.div_const _) hEi, integral_div, hf] at hi
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hEint _) hθ) (sq_nonneg c)).trans hi

/-- The local bounds imply a global lower bound with an explicit uncovered fraction. -/
theorem packed_lower (hadd : FormCalc.ResponseAdditive.Stmt)
    {R n s : ℕ} [NeZero R] (hn : 3 ≤ n) (hs : 0 < s) (hsR : s ≤ R)
    (β z θ δ u : ℝ) (hz : 0 < z) (hθ : 0 < θ) (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (k : Site R R)
    (hlocal : ∀ a : Site R R, MobExteriorBound (n := n) β (square a s) 2 δ fun η E =>
      let e := mobRightDir a s η
      θ*(‖Matrix.toEuclideanLin (mobTrialRotation e) e‖^2/(1+u)-E) ≤
        responseMin (condLaw β (square a s) η) (mobTrialWave (square a s)
          (mobWaveProfile k s)) z) :
    1/(1+u) - responseMin (torusLaw β R R n) (spinWave k) z / θ ≤
      1 - ((R / (s+1) : ℕ) : ℝ)^2 * ((s : ℝ)/R)^2 + ((n : ℝ)/((n : ℝ)-1))*δ := by
  classical
  let I := PackingIndex R s
  let Q : I → Finset (Site R R) := fun i => square (packingCorner i) s
  let X := waveLocal (by omega : 0 < n) (Finset.univ : Finset (Site R R)) k
  let Y : I → LocalFun (Site R R) n := fun i => waveLocal (by omega : 0 < n) (Q i) k
  obtain ⟨hdis, hsep⟩ := packing_separated (R := R) (s := s)
  have hdiff : ∀ i, ∀ q q' : Config (Site R R) n, (∀ x ∉ Q i, q x = q' x) →
      X.val q - (Y i).val q = X.val q' - (Y i).val q' :=
    fun i q q' h => waveLocal_difference (by omega) (Q i) k q q' h
  have hdep : ∀ i, ∀ q q' : Config (Site R R) n,
      (∀ x, (∀ j, j ≠ i → x ∉ Q j) → q x = q' x) → (Y i).val q = (Y i).val q' := by
    intro i q q' h
    change (waveLocal _ (Q i) k).val q = (waveLocal _ (Q i) k).val q'
    rw [waveLocal_val, waveLocal_val]
    apply Finset.sum_congr rfl
    intro x hx
    rw [h x fun j hji hxj => Finset.disjoint_left.mp (hdis i j hji.symm) hx hxj]
  obtain ⟨hint, hsum⟩ := hadd n R R (by omega) β I Q hdis hsep X Y hdiff hdep z hz
  dsimp only at hint hsum
  have hX : X.val = spinWave k := waveLocal_full (by omega) k
  rw [hX] at hsum
  let A := (boxFactor n R s)^2 * (θ * ((((n : ℝ)-1)/n)/(1+u)-δ))
  have hbox (i : I) : A ≤ ∫ η, responseMin (condLaw β (Q i) η)
      (fun q => (Y i).val (glue (Q i) q η)) z ∂torusLaw β R R n :=
    integrate_box hn hs β z θ δ u (hθ.le) hδ (packingCorner i) k
      (hlocal (packingCorner i)) (hint i)
  have htotal := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbox i)).trans hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I, PackingIndex,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at htotal
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hd : (n : ℝ)-1 ≠ 0 := by linarith
  let f := ((R / (s+1) : ℕ) : ℝ)^2 * ((s : ℝ)/R)^2
  let K := (n : ℝ)/((n : ℝ)-1)
  have hK : 0 ≤ K := by dsimp [K]; exact div_nonneg (by linarith) (by linarith)
  have h := (packing_fraction hs hsR)
  have hf : 0 ≤ f := h.1
  have hf' : f ≤ 1 := h.2.1
  have htotal' : θ*f*(1/(1+u)-K*δ) ≤
      responseMin (torusLaw β R R n) (spinWave k) z := by
    refine le_trans ?_ htotal
    dsimp [A, f, K]
    rw [boxFactor_sq hn]
    apply le_of_eq
    field_simp
  have htotal'' := (le_div_iff₀ hθ).mpr
    (show f*(1/(1+u)-K*δ)*θ ≤ _ from by simpa only [mul_comm θ, mul_assoc] using htotal')
  have h₁ : (1-f)*(1/(1+u)) ≤ 1-f :=
    mul_le_of_le_one_right (sub_nonneg.mpr hf') (div_le_one (by linarith) |>.mpr (by linarith))
  have h₂ : f*(K*δ) ≤ K*δ := mul_le_of_le_one_left (mul_nonneg hK hδ) hf'
  calc
    _ ≤ 1/(1+u)-f*(1/(1+u)-K*δ) := sub_le_sub_left htotal'' _
    _ = (1-f)*(1/(1+u)) + f*(K*δ) := by ring
    _ ≤ _ := add_le_add h₁ h₂

end

end SigmaModel.MobResponseLowerProof
