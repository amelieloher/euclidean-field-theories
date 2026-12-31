module

public import SigmaModel.Proofs.Spin.Smoothing.Main
public import SigmaModel.Proofs.Spin.Smoothing.Kernel
public import SigmaModel.Proofs.Spin.Smoothing.RoughJets
public import SigmaModel.Proofs.Loc.Near.PolyJets
public import SigmaModel.Proofs.Loc.Near.PolygonBudget
public import SigmaModel.Proofs.Loc.Near.QuadraticJets
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Ambient jets of the explicit patch for SpinActionSmoothing

The retained polynomials of L3267 are a finite sum. Their weighted coefficients
bound derivatives of the local explicit formula by one power of the strength.
-/

public section

namespace SigmaModel.SpinSmoothing

open LocNear LocDerivative LocSiteSums Bg

private theorem euclNorm_eq_length (z : Site 0 0) :
    euclNorm (toLattice z) = Real.sqrt (sqNorm z) := rfl

open Classical in
private noncomputable def polygonSites (σ : ℝ) (k : ℕ) :
    Finset (Fin k → Site 0 0 × Site 0 0) :=
  let S := (spinActionSites σ).image toPlane
  (Fintype.piFinset (fun _ : Fin k => S ×ˢ S)).filter (fun d => polyLength d ≤ σ ^ 5)

private theorem mem_polygonSites {σ : ℝ} {k : ℕ} {d : Fin k → Site 0 0 × Site 0 0} :
    d ∈ polygonSites σ k ↔ polyLength d ≤ σ ^ 5 := by
  classical
  simp only [polygonSites, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product]
  refine ⟨And.right, fun hd => ⟨fun j => ?_, hd⟩⟩
  have hsize : Real.sqrt (sqNorm (d j).1) + Real.sqrt (sqNorm (d j).2) ≤ σ ^ 5 :=
    (Finset.single_le_sum
      (f := fun l => Real.sqrt (sqNorm (d l).1) + Real.sqrt (sqNorm (d l).2))
      (fun _ _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Finset.mem_univ j)).trans hd
  have hmem (z : Site 0 0) (hz : Real.sqrt (sqNorm z) ≤ σ ^ 5) :
      z ∈ (spinActionSites σ).image toPlane := by
    refine Finset.mem_image.mpr ⟨toLattice z, ?_, ?_⟩
    · have h := (euclNorm_eq_length z).trans_le hz
      simp only [spinActionSites, Finset.mem_filter, spinWindow,
        Fintype.mem_piFinset, Finset.mem_Icc,
        Pi.zero_apply, zero_sub, zero_add]
      refine ⟨fun j => ?_, h⟩
      have hj := (ObsTorus.coord_abs_le (toLattice z) j).trans (h.trans (Nat.le_ceil _))
      exact_mod_cast abs_le.mp hj
    · rcases z with ⟨x, y⟩
      rfl
  exact ⟨hmem _ (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hsize),
    hmem _ (le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hsize)⟩

/-- The explicit polynomial sum evaluated using a fixed readout of lattice sites. -/
noncomputable def ambientPatchPoly {ι : Type} [Fintype ι] {n : ℕ}
    (a : PolyCoef) (b σ : ℝ) (sym : Finset (Bool × Bool × Bool))
    (locate : Site 0 0 → ι) (v : ι → Amb n) : ℝ :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
    ∑ d ∈ polygonSites σ p.2, a p.1 p.2 d * ambientPoly locate sym d 0 v

theorem ambientPatchPoly_trace {ι : Type} [Fintype ι] {n : ℕ}
    (a : PolyCoef) (b σ : ℝ) (sym : Finset (Bool × Bool × Bool))
    (locate : Site 0 0 → ι) (q : Config ι n) :
    ambientPatchPoly a b σ sym locate (ambientConfig q) =
      ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
        ∑' d, if polyLength d ≤ σ ^ 5 then a p.1 p.2 d * polyTermOn sym d 0 (q ∘ locate)
          else 0 := by
  classical
  unfold ambientPatchPoly
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [tsum_eq_sum (s := polygonSites σ p.2) (fun d hd => ite_eq_right
    (fun h => hd (mem_polygonSites.mpr h)))]
  exact Finset.sum_congr rfl fun d hd => by
    rw [ite_eq_left (mem_polygonSites.mp hd), ambientPoly_eq]

theorem ambientPatchPoly_jets (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type} [Fintype ι] (a : PolyCoef) (τ : ℕ → ℕ → ℝ) (A b σ : ℝ)
        (sym : Finset (Bool × Bool × Bool)) (locate : Site 0 0 → ι),
        0 < A → CoefBound a τ A → 1 ≤ b →
        let f := ambientPatchPoly (n := n) a b σ sym locate
        ContDiff ℝ (⊤ : ENat) f ∧ ∀ v, JetBound r f v (C * A * b) 18 := by
  classical
  obtain ⟨C, hC, hJets⟩ := ambientPoly_jets n r
  refine ⟨10 * C, by positivity, ?_⟩
  intro ι _ a τ A b σ sym locate hA hCoef hb f
  have hpSize {p : ℕ × ℕ} (hp : p ∈ polyOrders) : p.2 ≤ 3 := by
    simp [polyOrders] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpScale {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
      b ^ ((p.2 : ℤ) - p.1) ≤ b := by
    have h : (p.2 : ℤ) - p.1 ≤ 1 := by
      simp [polyOrders] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    simpa using zpow_le_zpow_right₀ hb h
  let h (p : ℕ × ℕ) (v : ι → Amb n) := ∑ d ∈ polygonSites σ p.2,
    a p.1 p.2 d • ambientPoly locate sym d 0 v
  have hh (p : ℕ × ℕ) (hp : p ∈ polyOrders) : ContDiff ℝ (⊤ : ENat) (h p) :=
    ContDiff.sum fun d _ => ((hJets (hpSize hp) locate sym d 0).1).const_smul _
  have hj (p : ℕ × ℕ) (hp : p ∈ polyOrders) (v : ι → Amb n) :
      JetBound r (h p) v (2 * C * A) 18 := by
    obtain ⟨hs, ht⟩ := weighted_polygon_budget hCoef hp
    let W (d : Fin p.2 → Site 0 0 × Site 0 0) :=
      |a p.1 p.2 d| * (displacementFactor d ^ 3 * Real.exp (τ p.1 p.2 * polyLength d))
    have hW₀ (d) : 0 ≤ W d := by
      have h := displacement_one_le d
      unfold W
      positivity
    have hsum : (∑ d ∈ polygonSites σ p.2, W d) ≤ A :=
      (hs.sum_le_tsum _ (fun x _ => hW₀ x)).trans ht
    have hm (d) : |a p.1 p.2 d| * (C * polygonMagnitude d) ≤ (2 * C) * W d := by
      have hh : polygonMagnitude d ≤ 2 * (displacementFactor d ^ 3 *
          Real.exp (τ p.1 p.2 * polyLength d)) := (polygonMagnitude_bound d).trans ?_
      · unfold W
        calc
          _ ≤ |a p.1 p.2 d| * (C * (2 * (displacementFactor d ^ 3 *
              Real.exp (τ p.1 p.2 * polyLength d)))) := by gcongr
          _ = _ := by ring
      · have h₁ := displacement_one_le d
        have h₂ := Real.one_le_exp (show 0 ≤ τ p.1 p.2 * polyLength d by
          have := (hCoef p hp).1
          unfold polyLength
          positivity)
        gcongr
        exact (le_self_pow₀ h₁ (by decide : 3 ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) h₂)
    have hjet := JetBound.sum (s := polygonSites σ p.2)
      (fun d _ => ((hJets (hpSize hp) locate sym d 0).2 v).const_smul
        (hJets (hpSize hp) locate sym d 0).1 (a p.1 p.2 d))
      (fun d _ => ((hJets (hpSize hp) locate sym d 0).1).const_smul (a p.1 p.2 d))
    intro j hj
    refine (hjet j hj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ ≤ ∑ d ∈ polygonSites σ p.2, (2 * C) * W d := Finset.sum_le_sum fun d _ => hm d
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have hf : ContDiff ℝ (⊤ : ENat) f := by
    unfold f ambientPatchPoly
    refine ContDiff.sum fun p hp => ?_
    simpa only [h, smul_eq_mul] using (hh p hp).const_smul (b ^ ((p.2 : ℤ) - p.1))
  refine ⟨hf, fun v => ?_⟩
  have hjet := JetBound.sum (s := polyOrders)
    (fun p hp => (hj p hp v).const_smul (hh p hp) (b ^ ((p.2 : ℤ) - p.1)))
    (fun p hp => (hh p hp).const_smul (b ^ ((p.2 : ℤ) - p.1)))
  intro j h_j
  refine (hjet j h_j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ ∑ p ∈ polyOrders, b * (2 * C * A) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_of_nonneg (zpow_nonneg (zero_le_one.trans hb) _)]
      gcongr
      exact hpScale hp
    _ = _ := by simp [polyOrders]; ring

open Classical in
private noncomputable def patchRead (σ : ℝ) (z : Lattice) : spinActionPatch σ 0 :=
  if h : z ∈ spinActionPatch σ 0 then ⟨z, h⟩ else ⟨0, spinWindow_centre 0 _⟩

private noncomputable def patchChord {n : ℕ} (σ : ℝ) (z : Lattice) :
    ((spinActionPatch σ 0 : Type) → Amb n) →L[ℝ] Amb n :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : spinActionPatch σ 0 => Amb n) (patchRead σ z) -
    ContinuousLinearMap.proj (patchRead σ 0)

noncomputable def ambientMainPatch {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ)
    (κ : Lattice → ℝ) (q : (spinActionPatch σ 0 : Type) → Amb n) : ℝ :=
  (-b / 4) * (∑ z ∈ spinActionSites σ, spinActionKernel σ κ z * ‖patchChord σ z q‖ ^ 2) +
    ambientPatchPoly (K.poly i) b σ K.sym (patchRead σ ∘ toLattice) q

private theorem kernel_finset_sum {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    (∑ z ∈ spinActionSites σ, spinActionKernel σ κ z) = 0 := by
  obtain ⟨c, C, _, _, hkernel⟩ := SpinActionKernelSpec.proof F
  have hzero : (0 : Lattice) ∈ spinActionSites σ := Finset.mem_filter.mpr
    ⟨spinWindow_centre 0 _, by simpa [euclNorm] using pow_nonneg (zero_le_one.trans hσ) 5⟩
  have hf : HasSum (spinActionKernel σ κ) (∑ z ∈ spinActionSites σ, spinActionKernel σ κ z) :=
    hasSum_sum_of_ne_finset_zero fun z hz => by
      have hne : z ≠ 0 := fun h => hz (h ▸ hzero)
      simp [spinActionKernel, hne, hz]
  exact hf.unique (hkernel κ hκ σ hσ).2.1

theorem ambientMainPatch_trace {n : ℕ} (K : StepRules) (i : ℕ) {σ : ℝ} (hσ : 3 ≤ σ)
    (b : ℝ) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (e : Sph n) (q : Config (spinActionPatch σ 0 : Type) n) :
    ambientMainPatch K i σ b κ (ambientConfig q) =
      spinActionMain K i σ b κ 0 (extend_patch e q) := by
  classical
  let p : Config Lattice n := q ∘ patchRead σ
  have hp (z : Lattice) (hz : z ∈ spinActionPatch σ 0) : p z = extend_patch e q z := by
    simp only [p, Function.comp_apply, patchRead, extend_patch, dite_eq_left hz]
  have hMainEq : spinActionMain K i σ b κ 0 p =
      spinActionMain K i σ b κ 0 (extend_patch e q) := main_dependsOn K i hσ b κ hp
  rw [← hMainEq]
  unfold ambientMainPatch spinActionMain
  rw [ambientPatchPoly_trace]
  congr 1
  · have hsq (z : Lattice) :
        ‖patchChord σ z (ambientConfig q)‖ ^ 2 = 2 - 2 * inner ℝ (p 0 : Amb n) (p z : Amb n) := by
      change ‖(p z : Amb n) - (p 0 : Amb n)‖ ^ 2 = _
      rw [norm_sub_sq_real, real_inner_comm (p z : Amb n) (p 0 : Amb n)]
      simp
      ring
    simp_rw [zero_add, hsq, mul_sub, ← mul_assoc, mul_comm _ (2 : ℝ),
      Finset.sum_sub_distrib, ← Finset.mul_sum, kernel_finset_sum hκ (by linarith : 1 ≤ σ)]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring

private theorem cutoff_kernel_abs {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    (∑ z ∈ spinActionSites σ, |spinActionKernel σ κ z|) ≤ 2 * F.upper := by
  classical
  let S := spinActionSites σ
  have hzero : (0 : Lattice) ∈ S := Finset.mem_filter.mpr
    ⟨spinWindow_centre 0 _, by simpa [euclNorm] using pow_nonneg (zero_le_one.trans hσ) 5⟩
  have habs : (∑ z ∈ S.erase 0, |κ z|) ≤ F.upper := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay _)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))
  have he : (∑ z ∈ S.erase 0, |spinActionKernel σ κ z|) = ∑ z ∈ S.erase 0, |κ z| := by
    apply Finset.sum_congr rfl
    intro z hz
    have hh := Finset.mem_erase.mp hz
    have hz' : z ∈ spinActionSites σ := hh.2
    exact congrArg abs (by rw [spinActionKernel, ite_eq_right hh.1, ite_eq_left hz'])
  change (∑ z ∈ S, |spinActionKernel σ κ z|) ≤ _
  rw [← Finset.sum_erase_add _ _ hzero, he, spinActionKernel, ite_eq_left rfl, abs_neg, two_mul]
  exact add_le_add habs ((Finset.abs_sum_le_sum_abs _ _).trans habs)

theorem ambientMainPatch_jets (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ) (F : FormClass)
        (τ : ℕ → ℕ → ℝ) (A : ℝ), 1 ≤ σ → 1 ≤ b → 0 < A → CoefBound (K.poly i) τ A →
        IsForm F κ →
        let G := ambientMainPatch (n := n) K i σ b κ
        ContDiff ℝ (⊤ : ENat) G ∧ ∀ q : Config (spinActionPatch σ 0 : Type) n,
          JetBound r G (ambientConfig q) ((2 * F.upper + C * A) * b) 18 := by
  obtain ⟨C, hC, hPoly⟩ := ambientPatchPoly_jets n r
  refine ⟨C, hC, ?_⟩
  intro K i σ b κ F τ A hσ hb hA hCoef hκ G
  let P := ambientPatchPoly (n := n) (K.poly i) b σ K.sym (patchRead σ ∘ toLattice)
  let f z (v : (spinActionPatch σ 0 : Type) → Amb n) := ‖patchChord σ z v‖ ^ 2
  let c z := (-b / 4) * spinActionKernel σ κ z
  let N (v : (spinActionPatch σ 0 : Type) → Amb n) := ∑ z ∈ spinActionSites σ, c z • f z v
  have hf z : ContDiff ℝ (⊤ : ENat) (f z) := ContDiff.norm_sq (𝕜 := ℝ) (patchChord σ z).contDiff
  have hN : ContDiff ℝ (⊤ : ENat) N := ContDiff.sum fun z _ => (hf z).const_smul _
  obtain ⟨hP, hPJ⟩ := hPoly (K.poly i) τ A b σ K.sym (patchRead σ ∘ toLattice) hA hCoef hb
  have hG : G = N + P := by
    funext v
    simp [G, ambientMainPatch, N, c, f, P, Finset.mul_sum, smul_eq_mul, mul_assoc]
  rw [hG]
  refine ⟨hN.add hP, fun q j hj => ?_⟩
  have hfJ z : JetBound r (f z) (ambientConfig q) 4 18 := by
    have hL : ‖patchChord (n := n) σ z‖ ≤ 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro v
      change ‖v (patchRead σ z) - v (patchRead σ 0)‖ ≤ 2 * ‖v‖
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
    have hq : ‖patchChord σ z (ambientConfig q) + 0‖ ≤ 2 := by
      rw [add_zero]
      change ‖(q (patchRead σ z) : Amb n) - (q (patchRead σ 0) : Amb n)‖ ≤ 2
      exact (norm_sub_le _ _).trans (by norm_num)
    intro k hk
    by_cases hk₀ : k = 0
    · subst k
      simp only [norm_iteratedFDeriv_zero, f, norm_pow, norm_norm, pow_zero, mul_one]
      exact (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hq) _).trans_eq (by norm_num)
    · have hh := affine_norm_sq_jet (patchChord σ z) 0 (ambientConfig q) hL hq k (by omega)
      refine (by simpa only [add_zero, f] using hh : ‖iteratedFDeriv ℝ k (f z)
        (ambientConfig q)‖ ≤ (2 : ℝ) ^ k * 2 * ‖patchChord (n := n) σ z‖).trans ?_
      calc
        _ ≤ (2 : ℝ) ^ k * 2 * 2 := by gcongr
        _ ≤ _ := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 18) k
          linarith
  have hNj := JetBound.sum (s := spinActionSites σ)
    (fun z _ => (hfJ z).const_smul (hf z) (c z)) (fun z _ => (hf z).const_smul _)
  rw [iteratedFDeriv_add_apply (hN.of_le (by simp)).contDiffAt (hP.of_le (by simp)).contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add (hNj j hj) (hPJ _ j hj)) |>.trans ?_
  have hcS : ∑ z ∈ spinActionSites σ, |c z| * 4 ≤ b * (2 * F.upper) := by
    simp_rw [c, abs_mul, abs_div, abs_neg, abs_of_nonneg (zero_le_one.trans hb),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have he (z : Lattice) : b / 4 * |spinActionKernel σ κ z| * 4 =
        b * |spinActionKernel σ κ z| := by ring
    simp_rw [he, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cutoff_kernel_abs hκ hσ) (zero_le_one.trans hb)
  calc
    _ ≤ (b * (2 * F.upper)) * (18 : ℝ) ^ j + C * A * b * (18 : ℝ) ^ j := by gcongr
    _ = _ := by ring

end SigmaModel.SpinSmoothing
