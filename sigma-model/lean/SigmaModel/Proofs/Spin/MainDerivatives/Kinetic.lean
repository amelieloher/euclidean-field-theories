module

public import SigmaModel.Statements.Spin.Action
import SigmaModel.Proofs.Loc.Near.QuadraticJets
import SigmaModel.Proofs.Loc.Near.WordAlgebra
public import SigmaModel.Proofs.Spin.Rough.Kinetic

/-!
# Kinetic rotation derivatives

The kinetic term of `SpinActionMainDerivatives` (L3259–L3260 and L3267).
For each displacement, only anchors incident to the word contribute.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinMainDerivatives

open LocNear
open ContinuousLinearMap

variable {G : Type} [Fintype G] {n : ℕ}

private noncomputable def pair (x y : G) (q : Config G n) : ℝ :=
  inner ℝ (q x : Amb n) (q y : Amb n)

private theorem pair_smooth (w : LocWord G n) (q : Config G n) (hw : w.IsUnit) (x y : G) :
    ContDiff ℝ w.length (fun t => pair x y (locSpinFlow w t q)) := by
  classical
  have h : ContDiff ℝ w.length (fun t => Bg.ambientConfig (locSpinFlow w t q)) := by
    simp only [spin_flow_ambient w hw]
    exact (smooth_ambient_flow w w.length).comp (contDiff_id.prodMk contDiff_const)
  have hx := (proj (R := ℝ) (φ := fun _ : G => Amb n) x).contDiff.comp h
  have hy := (proj (R := ℝ) (φ := fun _ : G => Amb n) y).contDiff.comp h
  simpa only [pair, Function.comp_apply, proj_apply, Bg.ambientConfig] using hx.inner ℝ hy

private theorem pair_word_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Fintype G] {n : ℕ} (w : LocWord G n) (q : Config G n),
      w.IsUnit → w.length = k → ∀ x y, |locWordDeriv w (pair x y) q| ≤ C := by
  obtain ⟨C, hC, hword⟩ := Bg.RotWordAmbient.proof k hk
  refine ⟨C * (2 * 2 ^ k), by positivity, ?_⟩
  intro G _ n w q hw hl x y
  classical
  let L : (G → Amb n) →L[ℝ] Amb n :=
    proj (R := ℝ) (φ := fun _ : G => Amb n) x - proj (R := ℝ) y
  let f : (G → Amb n) → ℝ := fun z => (-1 / 2 : ℝ) • ‖L z + 0‖ ^ 2
  have hL : ‖L‖ ≤ 2 := by
    apply L.opNorm_le_bound (by norm_num)
    intro z
    change ‖z x - z y‖ ≤ 2 * ‖z‖
    exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm z x, norm_le_pi_norm z y])
  have hval : ‖L (Bg.ambientConfig q) + 0‖ ≤ 2 := by
    change ‖(q x : Amb n) - (q y : Amb n) + 0‖ ≤ 2
    simpa [one_add_one_eq_two] using norm_sub_le (q x : Amb n) (q y : Amb n)
  have hsm : ContDiff ℝ w.length (fun z => ‖L z + 0‖ ^ 2) :=
    (affine_norm_sq_smooth L 0).of_le (by simp)
  have hf : ContDiff ℝ w.length f := hsm.const_smul _
  have he (p : Config G n) : pair x y p = f (Bg.ambientConfig p) + 1 := by
    change inner ℝ (p x : Amb n) (p y : Amb n) = (-1 / 2 : ℝ) •
      ‖(p x : Amb n) - (p y : Amb n) + 0‖ ^ 2 + 1
    rw [add_zero, norm_sub_sq_real]
    simp
    ring
  have hj (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      ‖iteratedFDeriv ℝ j f (Bg.ambientConfig q)‖ ≤ 2 * 2 ^ k := by
    have hle : (j : WithTop ℕ∞) ≤ w.length := by rw [hl]; exact_mod_cast hjk
    dsimp only [f]
    rw [iteratedFDeriv_const_smul_apply' (hsm.contDiffAt.of_le hle), norm_smul]
    have h := affine_norm_sq_jet L 0 (Bg.ambientConfig q) hL hval j hj
    have hpow : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hjk
    rw [Real.norm_eq_abs, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    calc
      _ ≤ (1 / 2 : ℝ) * (2 ^ j * 2 * ‖L‖) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := by nlinarith [mul_le_mul hpow hL (norm_nonneg L) (by positivity)]
  rw [word_eq_of_ambient_agreement w q hw (hl.symm ▸ hk) Finset.univ (fun _ _ => Finset.mem_univ _)
    (pair x y) f 1 hf (fun p _ => he p), ← Real.norm_eq_abs]
  exact hword n f q _ (hl ▸ hf.contDiffAt) hj w hl (fun a ha => (hw a ha).2)

omit [Fintype G] in
private theorem word_sum {I : Type*} (s : Finset I) (w : LocWord G n) (q : Config G n)
    (f : I → Config G n → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ w.length (fun t => f i (locSpinFlow w t q))) :
    locWordDeriv w (fun p => ∑ i ∈ s, f i p) q = ∑ i ∈ s, locWordDeriv w (f i) q := by
  simp only [locWordDeriv, iteratedFDeriv_fun_sum_apply (fun i hi => (hf i hi).contDiffAt),
    sum_apply]

private theorem anchor_word_bound [AddCommGroup G] (w : LocWord G n)
    (q : Config G n) (hw : w.IsUnit) (hk : 1 ≤ w.length)
    {C : ℝ} (hC : 0 ≤ C) (hpair : ∀ x y, |locWordDeriv w (pair x y) q| ≤ C) (v : G) :
    |locWordDeriv w (fun p => ∑ x : G, pair x (x + v) p) q| ≤ 2 * w.length * C := by
  classical
  let S := (w.map Prod.fst).toFinset
  let T := S ∪ S.map (Equiv.subRight v).toEmbedding
  have hs : ∀ a ∈ w, a.1 ∈ S := fun a ha =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have ht : T.card ≤ 2 * w.length := by
    have hS : S.card ≤ w.length := by
      simpa [S] using List.toFinset_card_le (w.map Prod.fst)
    have hT := Finset.card_union_le S (S.map (Equiv.subRight v).toEmbedding)
    rw [Finset.card_map] at hT
    change T.card ≤ S.card + S.card at hT
    omega
  have hoff (x : G) (hx : x ∉ T) : locWordDeriv w (pair x (x + v)) q = 0 := by
    have h₁ : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
    have h₂ : x + v ∉ S := by
      intro h
      apply hx
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x + v, h, by simp⟩)
    have he (t : Fin w.length → ℝ) : pair x (x + v) (locSpinFlow w t q) = pair x (x + v) q := by
      simp only [pair, flow_fixed_outside w q hw S hs t x h₁,
        flow_fixed_outside w q hw S hs t (x + v) h₂]
    simp only [locWordDeriv, he, iteratedFDeriv_const_of_ne (by omega : w.length ≠ 0)]
    rfl
  rw [word_sum Finset.univ w q (fun x p => pair x (x + v) p)
    (fun x _ => pair_smooth w q hw x (x + v))]
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => hoff x hx)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ T, C := Finset.sum_le_sum fun x _ => hpair x (x + v)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hC

private theorem kernel_sum_bound {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (σ : ℝ) (hσ : 1 ≤ σ) :
    ∑ z ∈ spinActionSites σ, |spinActionKernel σ κ z| ≤ 2 * F.upper := by
  classical
  let S := spinActionSites σ
  have hzero : (0 : Lattice) ∈ S := SpinRough.mem_actionSites.mpr
    (by simpa [euclNorm] using pow_nonneg (zero_le_one.trans hσ) 5)
  have hκsum : ∑ z ∈ S.erase 0, |κ z| ≤ F.upper := by
    apply le_trans _ (hκ.decay (S.erase 0))
    exact Finset.sum_le_sum fun z _ => le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))
  change (∑ z ∈ S, |spinActionKernel σ κ z|) ≤ _
  rw [← Finset.sum_erase_add _ _ hzero]
  have he (z : Lattice) (hz : z ∈ S.erase 0) : spinActionKernel σ κ z = κ z := by
    simp [spinActionKernel, (Finset.mem_erase.mp hz).1,
      (Finset.mem_erase.mp hz).2, S] at ⊢
  have hdiag : |spinActionKernel σ κ 0| ≤ ∑ z ∈ S.erase 0, |κ z| := by
    simp only [spinActionKernel, ite_true, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_congr rfl (fun z hz => congrArg abs (he z hz))]
  linarith

/-- The kinetic derivatives are bounded uniformly in the number of sites of the period. -/
theorem kinetic_word_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
      (T : Periods G) {F : FormClass} {κ : Lattice → ℝ} (_hκ : IsForm F κ)
      {b σ : ℝ} (_hb : 1 ≤ b) (_hσ : 1 ≤ σ) (q : Config G n) (w : LocWord G n),
      w.IsUnit → w.length = k →
      ContDiff ℝ w.length (fun t => SpinRough.cutEnergy T b σ κ (locSpinFlow w t q)) ∧
      |locWordDeriv w (SpinRough.cutEnergy T b σ κ) q| ≤ C * F.upper * b := by
  obtain ⟨C, hC, hpair⟩ := pair_word_bound k hk
  have hk₀ : 0 < k := by omega
  refine ⟨2 * C * k, by positivity, ?_⟩
  intro G _ _ n T F κ hκ b σ hb hσ q w hw hl
  classical
  let P (z : Lattice) (p : Config G n) := ∑ x : G, pair x (x + T.proj z) p
  let H (p : Config G n) := ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z * P z p
  have he : SpinRough.cutEnergy T b σ κ = fun p => (b / 2) * H p := by
    funext p
    simp only [SpinRough.cutEnergy, H, P, pair, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := spinActionSites σ)]
  have hp (z : Lattice) : ContDiff ℝ w.length (fun t => P z (locSpinFlow w t q)) :=
    ContDiff.sum fun x _ => pair_smooth w q hw x (x + T.proj z)
  have hz (z : Lattice) :
      ContDiff ℝ w.length (fun t => spinActionKernel σ κ z * P z (locSpinFlow w t q)) :=
    contDiff_const.mul (hp z)
  have hH : ContDiff ℝ w.length (fun t => H (locSpinFlow w t q)) := ContDiff.sum fun z _ => hz z
  rw [he]
  refine ⟨contDiff_const.mul hH, ?_⟩
  rw [word_smul w q _ H hH.contDiffAt]
  change |b / 2 * locWordDeriv w
    (fun p => ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z * P z p) q| ≤ _
  rw [word_sum _ w q _ (fun z _ => hz z)]
  simp_rw [word_smul w q _ (P _) ((hp _).contDiffAt)]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b / 2)]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  have hP (z : Lattice) : |locWordDeriv w (P z) q| ≤ 2 * k * C := by
    simpa only [P, hl] using anchor_word_bound w q hw (hl.symm ▸ hk) hC.le
      (hpair w q hw hl) (T.proj z)
  calc
    _ ≤ b / 2 * ∑ z ∈ spinActionSites σ, |spinActionKernel σ κ z| * (2 * k * C) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun z _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hP z) (abs_nonneg _)
    _ ≤ b / 2 * (2 * F.upper * (2 * k * C)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (kernel_sum_bound hκ σ hσ) (by positivity)) (by positivity)
    _ = _ := by ring

end SigmaModel.SpinMainDerivatives


