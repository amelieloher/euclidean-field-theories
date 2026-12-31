module

public import Phi44Eps.Statements.S9.Transfer
public import Phi44Eps.Proofs.S9.PathPosed.Means
import Phi44Eps.Proofs.S9.BackwardPath.WeightedSup
import Phi44Eps.Proofs.S9.Derivatives.Sites
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Absolute convergence of the series for the derivatives

Paper `paper/phi44eps.tex`, lines 3104 and 3200. `JetBound T n N p C` is the bound e.src.point for the values of `∂ⁿT(h)` at the functions `δ_{x₁},…,δ_{x_n}`: a power of the size of the source, a power of the distance to the origin, and a decay in the
diameter. If one direction decays fast and the others grow at most like a fixed power, then the terms of `jetSeries` are dominated by `∏_j (1+|x_j|)⁻⁴` (`abs_jetTerm_le`). All series of e.src.transfer are of this kind.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- The functions `δ_{x₁},…,δ_{x_n}`. -/
@[expose] noncomputable def deltas {n : ℕ} (x : Fin n → Site) : Fin n → Field := fun i => Pi.single (x i) 1

/-- `h` grows at most like `A(1+|x|)`. -/
@[expose] def GrowsBy (A : ℝ) (h : Field) : Prop := ∀ x, |h x| ≤ A * siteWeight x

/-- The bound of the values of `∂ⁿT` at the functions `δ_x` (e.src.point). -/
structure JetBound (T : SourceJet) (n N p : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ A, 1 ≤ A → ∀ h, GrowsBy A h → ∀ (x : Fin n → Site) (i : Fin n), |T n h (deltas x)| ≤ C * A ^ p * (siteWeight (x i) ^ p * ((1 + siteDiam x) ^ N)⁻¹)

theorem one_le_weight (x : Site) : 1 ≤ siteWeight x := by
  unfold siteWeight
  linarith [show 0 ≤ siteNorm x from norm_nonneg _]

theorem weight_add_le (x y : Site) : siteWeight (x + y) ≤ siteWeight x * siteWeight y := by
  have h : siteNorm (x + y) ≤ siteNorm x + siteNorm y := by
    have e : siteToSpace (x + y) = siteToSpace x + siteToSpace y := by
      ext k
      simp [siteToSpace]
    rw [siteNorm, e]
    exact norm_add_le _ _
  have h1 : 0 ≤ siteNorm x := norm_nonneg _
  have h2 : 0 ≤ siteNorm y := norm_nonneg _
  unfold siteWeight
  nlinarith

theorem weight_sub_comm (x y : Site) : siteWeight (x - y) = siteWeight (y - x) := by
  have e : siteToSpace (x - y) = -siteToSpace (y - x) := by
    ext k
    simp [siteToSpace]
  rw [siteWeight, siteWeight, siteNorm, siteNorm, e, norm_neg]

theorem weight_le_mul_sub (x y : Site) : siteWeight x ≤ siteWeight y * siteWeight (x - y) := by
  simpa using weight_add_le y (x - y)

theorem isSource_of_growsBy {A : ℝ} {h : Field} (hh : GrowsBy A h) : IsSource h := ⟨A, fun x => by simpa [siteWeight] using hh x⟩

theorem exists_growsBy {h : Field} (hh : IsSource h) : ∃ A, 1 ≤ A ∧ GrowsBy A h := by
  obtain ⟨a, ha⟩ := hh
  refine ⟨max a 1, le_max_right _ _, fun x => ?_⟩
  have h1 := ha x
  rw [pow_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (siteWeight_pos x).le)

theorem finite_support_single (x : Site) : (Pi.single x (1 : ℝ) : Field).support.Finite := (Set.finite_singleton x).subset Pi.support_single_subset

/-! ### The dominating sum -/

private theorem tsum_prod_fin {X : Type*} (f : X → ℝ≥0∞) (m : ℕ) : ∑' x : Fin m → X, ∏ i, f (x i) = (∑' y, f y) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => X).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]
    rw [pow_succ']

/-- The dominating function. -/
@[expose] noncomputable def domin {n : ℕ} (x : Fin n → Site) : ℝ := ∏ j, (siteWeight (x j) ^ 4)⁻¹

theorem domin_nonneg {n : ℕ} (x : Fin n → Site) : 0 ≤ domin x := prod_nonneg fun _ _ => inv_nonneg.2 (pow_nonneg (siteWeight_pos _).le _)

private theorem tsum_weight_ne_top : ∑' x : Site, ENNReal.ofReal ((siteWeight x ^ 4)⁻¹) ≠ ⊤ := by
  obtain ⟨S, hS, h⟩ := BackPath.exists_tsum_weight_le
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (ENNReal.tsum_le_tsum fun x => ?_) (h 0 4 le_rfl))
  rw [sub_zero, ← ENNReal.ofReal_pow (by positivity), inv_pow]
  rfl

theorem summable_weight : Summable fun x : Site => (siteWeight x ^ 4)⁻¹ := by
  refine (ENNReal.summable_toReal tsum_weight_ne_top).congr fun x => ENNReal.toReal_ofReal ?_
  exact inv_nonneg.2 (pow_nonneg (siteWeight_pos _).le _)

theorem summable_domin (n : ℕ) : Summable (domin : (Fin n → Site) → ℝ) := by
  have h : ∑' x : Fin n → Site, ENNReal.ofReal (domin x) ≠ ⊤ := by
    have e (x : Fin n → Site) : ENNReal.ofReal (domin x) = ∏ i, ENNReal.ofReal ((siteWeight (x i) ^ 4)⁻¹) :=
      ENNReal.ofReal_prod_of_nonneg fun _ _ => inv_nonneg.2 (pow_nonneg (siteWeight_pos _).le _)
    simp only [e]
    rw [tsum_prod_fin fun x : Site => ENNReal.ofReal ((siteWeight x ^ 4)⁻¹)]
    exact ENNReal.pow_ne_top tsum_weight_ne_top
  exact (ENNReal.summable_toReal h).congr fun x => ENNReal.toReal_ofReal (domin_nonneg x)

/-- The sum of the dominating function. -/
@[expose] noncomputable def dominSum (n : ℕ) : ℝ := ∑' x : Fin n → Site, domin x

theorem dominSum_nonneg (n : ℕ) : 0 ≤ dominSum n := tsum_nonneg domin_nonneg

/-! ### The terms -/

theorem weight_le_diam {n : ℕ} (x : Fin n → Site) (i j : Fin n) : siteWeight (x j) ≤ siteWeight (x i) * (1 + siteDiam x) := by
  refine (weight_le_mul_sub (x j) (x i)).trans (mul_le_mul_of_nonneg_left ?_ (siteWeight_pos _).le)
  have h := Derivatives.norm_sub_le_configDiam (fun i => siteToSpace (x i)) j i
  rw [siteWeight, siteNorm_sub]
  exact add_le_add le_rfl h

/-- The bounds of the directions: the direction `i₀` decays like `(1+|x|)^{-M}`, the others grow at most like `(1+|x|)^g`; `a_j` are the constants. -/
structure Slots {n : ℕ} (v : Fin n → Field) (a : Fin n → ℝ) (g M : ℕ) (i₀ : Fin n) : Prop where
  decay : ∀ x, |v i₀ x| ≤ a i₀ * (siteWeight x ^ M)⁻¹
  growth : ∀ j x, |v j x| ≤ a j * siteWeight x ^ g

theorem Slots.nonneg {n : ℕ} {v : Fin n → Field} {a : Fin n → ℝ} {g M : ℕ} {i₀ : Fin n} (hv : Slots v a g M i₀) (j : Fin n) : 0 ≤ a j := by
  have h := (abs_nonneg _).trans (hv.growth j 0)
  exact nonneg_of_mul_nonneg_left h (pow_pos (siteWeight_pos _) _)

/-- The conditions on the exponents. -/
structure Exponents (n N p g M : ℕ) : Prop where
  diam : (g + 4) * n ≤ N
  decay : p + (g + 4) * n ≤ M

/-- The product of the bounds of the directions. -/
private theorem prod_slots_le {n g M : ℕ} {v : Fin n → Field} {a : Fin n → ℝ} {i₀ : Fin n} (hv : Slots v a g M i₀) (x : Fin n → Site) :
    ∏ j, |v j (x j)| ≤ (∏ j, a j) * ((siteWeight (x i₀) ^ M)⁻¹ * ∏ j, siteWeight (x j) ^ g) := by
  have hw (j : Fin n) : 0 ≤ siteWeight (x j) ^ g := pow_nonneg (siteWeight_pos _).le _
  have hW : 0 ≤ (siteWeight (x i₀) ^ M)⁻¹ := inv_nonneg.2 (pow_nonneg (siteWeight_pos _).le _)
  have h1 : ∏ j ∈ univ.erase i₀, |v j (x j)| ≤ ∏ j ∈ univ.erase i₀, a j * siteWeight (x j) ^ g := Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hv.growth j _
  have h2 : 0 ≤ ∏ j ∈ univ.erase i₀, a j * siteWeight (x j) ^ g := prod_nonneg fun j _ => mul_nonneg (hv.nonneg j) (hw j)
  have h3 : a i₀ * (siteWeight (x i₀) ^ M)⁻¹ ≤ a i₀ * (siteWeight (x i₀) ^ M)⁻¹ * siteWeight (x i₀) ^ g :=
    le_mul_of_one_le_right (mul_nonneg (hv.nonneg _) hW) (one_le_pow₀ (one_le_weight _))
  calc ∏ j, |v j (x j)| = |v i₀ (x i₀)| * ∏ j ∈ univ.erase i₀, |v j (x j)| := (mul_prod_erase univ (fun j => |v j (x j)|) (mem_univ i₀)).symm
    _ ≤ a i₀ * (siteWeight (x i₀) ^ M)⁻¹ * siteWeight (x i₀) ^ g * ∏ j ∈ univ.erase i₀, a j * siteWeight (x j) ^ g :=
        mul_le_mul ((hv.decay _).trans h3) h1 (prod_nonneg fun j _ => abs_nonneg _) (mul_nonneg (mul_nonneg (hv.nonneg _) hW) (hw _))
    _ = (siteWeight (x i₀) ^ M)⁻¹ * (a i₀ * siteWeight (x i₀) ^ g * ∏ j ∈ univ.erase i₀, a j * siteWeight (x j) ^ g) := by ring
    _ = (siteWeight (x i₀) ^ M)⁻¹ * ∏ j, a j * siteWeight (x j) ^ g := by rw [mul_prod_erase univ (fun j => a j * siteWeight (x j) ^ g) (mem_univ i₀)]
    _ = _ := by rw [prod_mul_distrib]; ring

private theorem weight_algebra {n N p g M : ℕ} {W D G F : ℝ} (hW : 1 ≤ W) (hD : 1 ≤ D) (he : Exponents n N p g M) (_hG : 0 < G) (hF : 0 < F) (h : G * F ≤ W ^ ((g + 4) * n) * D ^ ((g + 4) * n)) :
    (W ^ M)⁻¹ * G * (W ^ p * (D ^ N)⁻¹) ≤ F⁻¹ := by
  have hW0 := one_pos.trans_le hW
  have hD0 := one_pos.trans_le hD
  have h1 : W ^ p * (G * F) ≤ W ^ M * D ^ N := by
    calc _ ≤ W ^ p * (W ^ ((g + 4) * n) * D ^ ((g + 4) * n)) := mul_le_mul_of_nonneg_left h (pow_nonneg hW0.le _)
      _ = W ^ (p + (g + 4) * n) * D ^ ((g + 4) * n) := by rw [pow_add, mul_assoc]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hW he.decay) (pow_le_pow_right₀ hD he.diam) (pow_nonneg hD0.le _) (pow_nonneg hW0.le _)
  have e : (W ^ M)⁻¹ * G * (W ^ p * (D ^ N)⁻¹) = W ^ p * G / (W ^ M * D ^ N) := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [e, div_le_iff₀ (mul_pos (pow_pos hW0 _) (pow_pos hD0 _)), inv_mul_eq_div, le_div_iff₀ hF]
  linarith

section Terms

variable {T : SourceJet} {n N p g M : ℕ} {C A : ℝ} {h : Field} {v : Fin n → Field} {a : Fin n → ℝ} {i₀ : Fin n}

/-- The product of the directions against the bound of the values. -/
theorem slots_weight_le (he : Exponents n N p g M) (hv : Slots v a g M i₀) (x : Fin n → Site) :
    (∏ j, |v j (x j)|) * (siteWeight (x i₀) ^ p * ((1 + siteDiam x) ^ N)⁻¹) ≤ (∏ j, a j) * domin x := by
  have hD0 : 0 ≤ siteDiam x := Metric.diam_nonneg
  have hW := siteWeight_pos (x i₀)
  have h2 := prod_slots_le hv x
  have h7 : (∏ j, siteWeight (x j) ^ g) * ∏ j, siteWeight (x j) ^ 4 ≤ siteWeight (x i₀) ^ ((g + 4) * n) * (1 + siteDiam x) ^ ((g + 4) * n) := by
    rw [← prod_mul_distrib, ← mul_pow]
    calc _ ≤ ∏ _j : Fin n, (siteWeight (x i₀) * (1 + siteDiam x)) ^ (g + 4) := by
          refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (pow_nonneg (siteWeight_pos _).le _) (pow_nonneg (siteWeight_pos _).le _)) fun j _ => ?_
          rw [← pow_add]
          exact pow_le_pow_left₀ (siteWeight_pos _).le (weight_le_diam x i₀ j) _
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  have ha : 0 ≤ ∏ j, a j := prod_nonneg fun j _ => hv.nonneg j
  have hg : 0 < ∏ j, siteWeight (x j) ^ g := prod_pos fun j _ => pow_pos (siteWeight_pos _) _
  have key := weight_algebra (one_le_weight (x i₀)) (by linarith : 1 ≤ 1 + siteDiam x) he hg (prod_pos fun j _ => pow_pos (siteWeight_pos (x j)) 4) h7
  rw [← prod_inv_distrib] at key
  refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg hW.le _) (inv_nonneg.2 (pow_nonneg (by linarith) _)))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left key ha)
  ring

theorem abs_jetTerm_le (hT : JetBound T n N p C) (he : Exponents n N p g M) (hA : 1 ≤ A) (hh : GrowsBy A h) (hv : Slots v a g M i₀) (x : Fin n → Site) :
    |jetTerm T h v x| ≤ (∏ j, a j) * (C * A ^ p) * domin x := by
  have hCA : 0 ≤ C * A ^ p := mul_nonneg hT.nonneg (pow_nonneg (zero_le_one.trans hA) _)
  rw [jetTerm, abs_mul, abs_prod]
  refine (mul_le_mul_of_nonneg_left (hT.bound A hA h hh x i₀) (prod_nonneg fun j _ => abs_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (slots_weight_le he hv x) hCA) |>.trans (le_of_eq ?_)
  · ring
  · ring

theorem summable_jetTerm (hT : JetBound T n N p C) (he : Exponents n N p g M) (hA : 1 ≤ A) (hh : GrowsBy A h) (hv : Slots v a g M i₀) : Summable (jetTerm T h v) :=
  Summable.of_norm_bounded ((summable_domin n).mul_left _) fun x => by rw [Real.norm_eq_abs]; exact abs_jetTerm_le hT he hA hh hv x

theorem abs_jetSeries_le (hT : JetBound T n N p C) (he : Exponents n N p g M) (hA : 1 ≤ A) (hh : GrowsBy A h) (hv : Slots v a g M i₀) :
    |jetSeries T h v| ≤ (∏ j, a j) * (C * A ^ p) * dominSum n := by
  rw [← Real.norm_eq_abs, jetSeries, dominSum, ← tsum_mul_left]
  exact tsum_of_norm_bounded ((summable_domin n).mul_left _).hasSum fun x => by rw [Real.norm_eq_abs]; exact abs_jetTerm_le hT he hA hh hv x

/-- Convergence of the series, if the source and the directions converge at every site, with common bounds. -/
theorem tendsto_jetSeries {ι : Type*} {F : Filter ι} (hT : JetBound T n N p C) (he : Exponents n N p g M) (hA : 1 ≤ A) {hs : ι → Field} (hh : ∀ i, GrowsBy A (hs i)) {vs : ι → Fin n → Field}
    (hv : ∀ i, Slots (vs i) a g M i₀) (h1 : ∀ x : Fin n → Site, Tendsto (fun i => T n (hs i) (deltas x)) F (𝓝 (T n h (deltas x)))) (h2 : ∀ j x, Tendsto (fun i => vs i j x) F (𝓝 (v j x))) :
    Tendsto (fun i => jetSeries T (hs i) (vs i)) F (𝓝 (jetSeries T h v)) := by
  refine tendsto_tsum_of_dominated_convergence ((summable_domin n).mul_left ((∏ j, a j) * (C * A ^ p))) (fun x => ?_) (.of_forall fun i x => ?_)
  · exact (tendsto_finsetProd _ fun j _ => h2 j (x j)).mul (h1 x)
  · rw [Real.norm_eq_abs]
    exact abs_jetTerm_le hT he hA (hh i) (hv i) x

end Terms

/-! ### One more direction -/

/-- The directions `v` followed by `u`. -/
@[expose] noncomputable def snoc {n : ℕ} (v : Fin n → Field) (u : Field) : Fin (n + 1) → Field := Fin.snoc (α := fun _ => Field) v u

theorem snoc_castSucc {n : ℕ} (v : Fin n → Field) (u : Field) (j : Fin n) : snoc v u j.castSucc = v j := by simp [snoc]

theorem snoc_last {n : ℕ} (v : Fin n → Field) (u : Field) : snoc v u (Fin.last n) = u := by simp [snoc]

/-- The values at the last site `y`, summed over the other sites. -/
@[expose] noncomputable def grad (T : SourceJet) {n : ℕ} (h : Field) (v : Fin n → Field) (y : Site) : ℝ := jetSeries T h (snoc v (Pi.single y 1))

private theorem jetTerm_snoc (T : SourceJet) {n : ℕ} (h : Field) (v : Fin n → Field) (u : Field) (x : Fin n → Site) (z : Site) :
    jetTerm T h (snoc v u) (Fin.snoc (α := fun _ => Site) x z) = u z * ((∏ j, v j (x j)) * T (n + 1) h (deltas (Fin.snoc (α := fun _ => Site) x z))) := by
  rw [jetTerm, Fin.prod_univ_castSucc]
  simp only [snoc_castSucc, snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  change _ * _ * T (n + 1) h (deltas _) = _
  ring

/-- The sum over the last site can be taken last. -/
private theorem hasSum_last {T : SourceJet} {n : ℕ} {h : Field} {v : Fin n → Field} {u : Field} (hs : Summable (jetTerm T h (snoc v u))) :
    HasSum (fun z => u z * ∑' x : Fin n → Site, (∏ j, v j (x j)) * T (n + 1) h (deltas (Fin.snoc (α := fun _ => Site) x z))) (jetSeries T h (snoc v u)) := by
  let e : Site × (Fin n → Site) ≃ (Fin (n + 1) → Site) := Fin.snocEquiv fun _ => Site
  have he (p : Site × (Fin n → Site)) : jetTerm T h (snoc v u) (e p) = u p.1 * ((∏ j, v j (p.2 j)) * T (n + 1) h (deltas (Fin.snoc (α := fun _ => Site) p.2 p.1))) := jetTerm_snoc T h v u p.2 p.1
  have h1 : Summable fun p => jetTerm T h (snoc v u) (e p) := e.summable_iff.2 hs
  have h2 := h1.hasSum.prod_fiberwise fun z => (h1.prod_factor z).hasSum
  rw [e.tsum_eq (jetTerm T h (snoc v u))] at h2
  refine h2.congr_fun fun z => ?_
  simp only [he, tsum_mul_left]

theorem grad_eq {T : SourceJet} {n : ℕ} {h : Field} {v : Fin n → Field} {y : Site} (hs : Summable (jetTerm T h (snoc v (Pi.single y 1)))) :
    grad T h v y = ∑' x : Fin n → Site, (∏ j, v j (x j)) * T (n + 1) h (deltas (Fin.snoc (α := fun _ => Site) x y)) := by
  have h1 := hasSum_last hs
  rw [grad, ← h1.tsum_eq, tsum_eq_single y fun z hz => by rw [Pi.single_eq_of_ne hz, zero_mul], Pi.single_eq_same, one_mul]

/-- **Expansion of the last direction.** -/
theorem hasSum_grad {T : SourceJet} {n : ℕ} {h : Field} {v : Fin n → Field} {u : Field} (hs : Summable (jetTerm T h (snoc v u))) (hs' : ∀ y, Summable (jetTerm T h (snoc v (Pi.single y 1)))) :
    HasSum (fun y => u y * grad T h v y) (jetSeries T h (snoc v u)) := by
  simp only [fun y => grad_eq (hs' y)]
  exact hasSum_last hs

end Phi44Eps.Proofs.Transfer
