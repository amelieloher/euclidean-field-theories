module

public import Phi44Eps.Proofs.S7.Bounds.Absolute
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Coupling.Convolution
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# A join with a factor of total mass zero

Paper `paper/phi44eps.tex`, lines 2222–2229. The integral of a test function with Lipschitz constant one and `|f| ≤ 1` against `𝒥_B(E,μ)` or `𝒥_B(μ,E)` is at most `3 ‖E‖_Lip |μ|`, if `B` and its complement
have three elements: for fixed positions of the other factor, `f` is a function of the four points of `E` with Lipschitz constant three.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

/-! ### The norm against functions with Lipschitz constant three -/

private theorem abs_integral_le {m : ℕ} {R : ℝ} {E : (Fin m → Site) → ℝ} (hE : lipNorm R E < ⊤) {f : (Fin m → Space) → ℝ} (hf : IsLipschitzTest f) :
    |shapeIntegral R E f| ≤ (lipNorm R E).toReal := by
  have h (h : (Fin m → Space) → ℝ) (hh : IsLipschitzTest h) : shapeIntegral R E h ≤ (lipNorm R E).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hE.ne).1 (le_iSup₂ (f := fun (f : (Fin m → Space) → ℝ) (_ : IsLipschitzTest f) => ENNReal.ofReal (shapeIntegral R E f)) h hh)
  refine abs_le'.2 ⟨h f hf, ?_⟩
  have h2 : IsLipschitzTest fun z => -f z := ⟨fun z c => congrArg _ (hf.1 z c), fun z z' => by rw [neg_sub_neg, abs_sub_comm]; exact hf.2 z z'⟩
  refine le_of_eq_of_le ?_ (h _ h2)
  rw [shapeIntegral, shapeIntegral, ← tsum_neg]
  exact tsum_congr fun x => (mul_neg _ _).symm

/-- The same for a function of the points with labels `κ`, and Lipschitz constant three. -/
private theorem abs_label_le {κ : Type} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m) (i₀ : κ) {R : ℝ} {E : (Fin m → Site) → ℝ} (hE : lipNorm R E < ⊤) (hs : Shift E) {E' : (κ → Site) → ℝ}
    (hE' : ∀ x, E (x ∘ e.symm) = E' x) {h : (κ → Space) → ℝ} (h1 : ∀ (z : κ → Space) (c : Space), h (fun i => z i + c) = h z) (h2 : ∀ z z', |h z - h z'| ≤ 3 * ∑ i, ‖z i - z' i‖) :
    |∑' x : Pin i₀, E' x.1 * h fun i => scaledSite R (x.1 i)| ≤ 3 * (lipNorm R E).toReal := by
  let f : (Fin m → Space) → ℝ := fun z => 3⁻¹ * h (z ∘ e)
  have hf : IsLipschitzTest f := by
    refine ⟨fun z c => congrArg (3⁻¹ * ·) (h1 (z ∘ e) c), fun z z' => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), inv_mul_le_iff₀ (by norm_num)]
    refine (h2 _ _).trans_eq ?_
    rw [← e.sum_comp fun j => ‖z j - z' j‖]
    rfl
  let F : (Fin m → Site) → ℝ := fun x => E x * f fun i => scaledSite R (x i)
  have hF : Shift F := fun x c => by
    change E _ * f (fun i => scaledSite R (x i + c)) = _
    simp only [scaled_add]
    rw [hs x c, hf.1 (fun i => scaledSite R (x i)) (scaledSite R c)]
  have h3 : ∑' x : Pin i₀, E' x.1 * h (fun i => scaledSite R (x.1 i)) = 3 * shapeIntegral R E f := by
    rw [shapeIntegral, ← tsum_pin_fin hF e i₀, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    have h4 : ((fun i => scaledSite R ((x.1 ∘ e.symm) i)) ∘ e) = fun i => scaledSite R (x.1 i) := by funext i; simp
    change _ = 3 * (E (x.1 ∘ e.symm) * (3⁻¹ * h ((fun i => scaledSite R ((x.1 ∘ e.symm) i)) ∘ e)))
    rw [hE', h4]
    ring
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le hE hf) (by norm_num)

/-! ### Joins against bounded functions -/

section Join

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ℝ} {B : Finset ι} {a : (Option B → Site) → ℝ} {b : (Option (Bᶜ : Finset ι) → Site) → ℝ} {φ : (ι → Site) → ℝ} {i₀ : ι}

/-- The terms of a join against `φ`, in the coordinates `joinEquiv`. -/
@[expose] noncomputable def joinTerm (R : ℝ) (B : Finset ι) (a : (Option B → Site) → ℝ) (b : (Option (Bᶜ : Finset ι) → Site) → ℝ) (φ : (ι → Site) → ℝ) (h₀ : i₀ ∈ B)
    (p : Pin (some ⟨i₀, h₀⟩ : Option B) × Site × Pin (none : Option (Bᶜ : Finset ι))) : ℝ :=
  smoothingKernel R p.2.1 * (a p.1.1 * b p.2.2.1) * φ (joinSites B p.1.1 p.2.1 p.2.2.1)

theorem summable_joinTerm (h₀ : i₀ ∈ B) (ha : Summable fun y : Pin (some ⟨i₀, h₀⟩ : Option B) => a y.1) (hb : Summable fun u : Pin (none : Option (Bᶜ : Finset ι)) => b u.1)
    (hφ : ∀ x, |φ x| ≤ 1) : Summable (joinTerm R B a b φ h₀) := by
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  have h1 := ha.abs.mul_of_nonneg ((hasSum_kernel R).summable.mul_of_nonneg hb.abs hK0 fun _ => abs_nonneg _) (fun _ => abs_nonneg _) fun _ => mul_nonneg (hK0 _) (abs_nonneg _)
  refine Summable.of_norm_bounded h1 fun p => ?_
  rw [Real.norm_eq_abs, joinTerm, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hK0 _)]
  refine (mul_le_of_le_one_right (by have := hK0 p.2.1; positivity) (hφ _)).trans_eq ?_
  ring

/-- The sum over the configurations of a join, and all series in it. -/
theorem join_sum (h₀ : i₀ ∈ B) (hs : Shift b) (ha : Summable fun y : Pin (some ⟨i₀, h₀⟩ : Option B) => a y.1) (hb : Summable fun u : Pin (none : Option (Bᶜ : Finset ι)) => b u.1)
    (hφ : ∀ x, |φ x| ≤ 1) :
    (Summable fun x : Pin i₀ => joinShape R B a b x.1 * φ x.1) ∧ ∑' x : Pin i₀, joinShape R B a b x.1 * φ x.1 = ∑' p, joinTerm R B a b φ h₀ p := by
  let U (p : Pin i₀ × Site × Site) : ℝ :=
    smoothingKernel R (p.2.1 - p.2.2) * (a (attachSite (fun i : B => p.1.1 i) p.2.1) * b (attachSite (fun i : (Bᶜ : Finset ι) => p.1.1 i) p.2.2)) * φ p.1.1
  have hU (p : Pin i₀ × Site × Site) : joinTerm R B a b φ h₀ ((joinEquiv B i₀ h₀).symm p) = U p := by
    have h2 : joinSites B ((joinEquiv B i₀ h₀).symm p).1.1 ((joinEquiv B i₀ h₀).symm p).2.1 ((joinEquiv B i₀ h₀).symm p).2.2.1 = p.1.1 :=
      congrArg (fun q => q.1.1) ((joinEquiv B i₀ h₀).apply_symm_apply p)
    have h3 : b ((joinEquiv B i₀ h₀).symm p).2.2.1 = b (attachSite (fun i : (Bᶜ : Finset ι) => p.1.1 i) p.2.2) := hs.sub _ _
    rw [joinTerm, h2, h3]
    rfl
  have hT := summable_joinTerm (R := R) h₀ ha hb hφ
  have hS : Summable U := ((joinEquiv B i₀ h₀).symm.summable_iff.2 hT).congr hU
  have hf (x : Pin i₀) : ∑' p : Site × Site, U (x, p) = joinShape R B a b x.1 * φ x.1 := by rw [joinShape, ← tsum_mul_right]
  refine ⟨hS.prod.congr hf, ?_⟩
  rw [← tsum_congr hf, ← hS.tsum_prod, ← (joinEquiv B i₀ h₀).symm.tsum_eq]
  exact tsum_congr fun p => (hU p).symm

theorem join_fiber (h₀ : i₀ ∈ B) (hs : Shift b) (ha : Summable fun y : Pin (some ⟨i₀, h₀⟩ : Option B) => a y.1) (hb : Summable fun u : Pin (none : Option (Bᶜ : Finset ι)) => b u.1) (x : Pin i₀) :
    Summable fun p : Site × Site => smoothingKernel R (p.1 - p.2) * (a (attachSite (fun i : B => x.1 i) p.1) * b (attachSite (fun i : (Bᶜ : Finset ι) => x.1 i) p.2)) := by
  have hT := (joinEquiv B i₀ h₀).symm.summable_iff.2 (summable_joinTerm (R := R) (φ := fun _ => 1) h₀ ha hb fun _ => by rw [abs_one])
  refine (hT.prod_factor x).congr fun p => ?_
  have h3 : b ((joinEquiv B i₀ h₀).symm (x, p)).2.2.1 = b (attachSite (fun i : (Bᶜ : Finset ι) => x.1 i) p.2) := hs.sub _ _
  rw [Function.comp_apply, joinTerm, mul_one, h3]
  rfl

/-! ### One factor of mass zero -/

/-- The points of a join, in the space. -/
private noncomputable def joinSpace (B : Finset ι) (y : Option B → Space) (v : Space) (u : Option (Bᶜ : Finset ι) → Space) : ι → Space := fun i =>
  if h : i ∈ B then y (some ⟨i, h⟩) else y none - v + u (some ⟨i, mem_compl.2 h⟩)

private theorem scaled_sub (R : ℝ) (x y : Site) : scaledSite R (x - y) = scaledSite R x - scaledSite R y := by
  rw [scaledSite, scaledSite, scaledSite, siteToSpace_sub, smul_sub]

private theorem scaled_joinSites (y : Option B → Site) (v : Site) (u : Option (Bᶜ : Finset ι) → Site) :
    (fun i => scaledSite R (joinSites B y v u i)) = joinSpace B (fun o => scaledSite R (y o)) (scaledSite R v) fun o => scaledSite R (u o) := by
  funext i
  rw [joinSites, joinSpace]
  split_ifs
  · rfl
  · rw [scaled_add, scaled_sub]

private theorem sum_split (F : ι → ℝ) : ∑ i, F i = ∑ i : B, F i + ∑ i : (Bᶜ : Finset ι), F i := by
  rw [sum_coe_sort B F, sum_coe_sort Bᶜ F, sum_add_sum_compl]

private theorem left_lipschitz (hB : #(Bᶜ : Finset ι) = 3) (y y' : Option B → Space) (v : Space) (u : Option (Bᶜ : Finset ι) → Space) :
    ∑ i, ‖joinSpace B y v u i - joinSpace B y' v u i‖ ≤ 3 * ∑ o, ‖y o - y' o‖ := by
  rw [sum_split (B := B), Fintype.sum_option]
  have h1 (i : B) : ‖joinSpace B y v u i - joinSpace B y' v u i‖ = ‖y (some i) - y' (some i)‖ := by rw [joinSpace, joinSpace, dite_eq_left i.2, dite_eq_left i.2]
  have h2 (i : (Bᶜ : Finset ι)) : ‖joinSpace B y v u i - joinSpace B y' v u i‖ = ‖y none - y' none‖ := by
    rw [joinSpace, joinSpace, dite_eq_right (mem_compl.1 i.2), dite_eq_right (mem_compl.1 i.2), add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  simp only [h1, h2, sum_const, card_univ, Fintype.card_coe, hB, nsmul_eq_mul]
  have h3 : 0 ≤ ∑ i : B, ‖y (some i) - y' (some i)‖ := sum_nonneg fun _ _ => norm_nonneg _
  push_cast
  linarith

private theorem right_lipschitz (hB : #(Bᶜ : Finset ι) = 3) (y : Option B → Space) (v : Space) (u u' : Option (Bᶜ : Finset ι) → Space) :
    ∑ i, ‖joinSpace B y v (fun o => u o - u none) i - joinSpace B y v (fun o => u' o - u' none) i‖ ≤ 3 * ∑ o, ‖u o - u' o‖ := by
  rw [sum_split (B := B), Fintype.sum_option]
  have h1 (i : B) : ‖joinSpace B y v (fun o => u o - u none) i - joinSpace B y v (fun o => u' o - u' none) i‖ = 0 := by
    rw [joinSpace, joinSpace, dite_eq_left i.2, dite_eq_left i.2, sub_self, norm_zero]
  have h2 (i : (Bᶜ : Finset ι)) : ‖joinSpace B y v (fun o => u o - u none) i - joinSpace B y v (fun o => u' o - u' none) i‖ ≤ ‖u (some i) - u' (some i)‖ + ‖u none - u' none‖ := by
    rw [joinSpace, joinSpace, dite_eq_right (mem_compl.1 i.2), dite_eq_right (mem_compl.1 i.2), add_sub_add_left_eq_sub, sub_sub_sub_comm]
    exact norm_sub_le _ _
  simp only [h1, sum_const_zero, zero_add]
  refine (sum_le_sum fun i _ => h2 i).trans ?_
  rw [sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_coe, hB, nsmul_eq_mul]
  have h3 : 0 ≤ ∑ i : (Bᶜ : Finset ι), ‖u (some i) - u' (some i)‖ := sum_nonneg fun _ _ => norm_nonneg _
  push_cast
  linarith

variable {m : ℕ} {E : (Fin m → Site) → ℝ} {f : (Fin 6 → Space) → ℝ}

private theorem test_shift (hf : IsLipschitzTest f) {B : Finset (Fin 6)} (y : Option B → Space) (v : Space) (u : Option (Bᶜ : Finset (Fin 6)) → Space) (c : Space) :
    f (joinSpace B (fun o => y o + c) v u) = f (joinSpace B y v u) := by
  rw [← hf.1 (joinSpace B y v u) c]
  refine congrArg f (funext fun i => ?_)
  rw [joinSpace, joinSpace]
  split_ifs
  · rfl
  · abel

/-- `|∫ f d𝒥_B(E,μ)| ≤ 3 ‖E‖_Lip |μ|`. -/
theorem join_left_le {B : Finset (Fin 6)} {a : (Option B → Site) → ℝ} {b : (Option (Bᶜ : Finset (Fin 6)) → Site) → ℝ} {i₀ : Fin 6} (h₀ : i₀ ∈ B) (hB : #(Bᶜ : Finset (Fin 6)) = 3)
    (e : Option B ≃ Fin m) (hE : lipNorm R E < ⊤) (hEs : Shift E) (hEa : ∀ x, E (x ∘ e.symm) = a x) (hs : Shift b) (ha : Summable fun y : Pin (some ⟨i₀, h₀⟩ : Option B) => a y.1)
    (hb : Summable fun u : Pin (none : Option (Bᶜ : Finset (Fin 6))) => b u.1) (hf : IsLipschitzTest f ∧ ∀ z, |f z| ≤ 1) :
    |∑' x : Pin i₀, joinShape R B a b x.1 * f fun i => scaledSite R (x.1 i)| ≤ 3 * (lipNorm R E).toReal * ∑' u : Pin (none : Option (Bᶜ : Finset (Fin 6))), |b u.1| := by
  have hφ (x : Fin 6 → Site) : |f fun i => scaledSite R (x i)| ≤ 1 := hf.2 _
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  rw [(join_sum (φ := fun x => f fun i => scaledSite R (x i)) h₀ hs ha hb hφ).2]
  have hT := summable_joinTerm (R := R) (φ := fun x => f fun i => scaledSite R (x i)) h₀ ha hb hφ
  have hT2 : Summable fun p => joinTerm R B a b (fun x => f fun i => scaledSite R (x i)) h₀ (Equiv.prodComm (Site × Pin (none : Option (Bᶜ : Finset (Fin 6)))) _ p) :=
    (Equiv.prodComm _ _).summable_iff.2 hT
  rw [← (Equiv.prodComm _ _).tsum_eq, hT2.tsum_prod]
  have hg := (Coupling.hasSum_mul_pair (hasSum_kernel R) hb.abs.hasSum).mul_left (3 * (lipNorm R E).toReal)
  rw [one_mul] at hg
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hg fun p => ?_
  have h1 (y : Pin (some ⟨i₀, h₀⟩ : Option B)) : joinTerm R B a b (fun x => f fun i => scaledSite R (x i)) h₀ ((Equiv.prodComm _ _) (p, y)) =
      smoothingKernel R p.1 * b p.2.1 * (a y.1 * (fun z : Option B → Space => f (joinSpace B z (scaledSite R p.1) fun o => scaledSite R (p.2.1 o))) fun o => scaledSite R (y.1 o)) := by
    change smoothingKernel R p.1 * (a y.1 * b p.2.1) * f (fun i => scaledSite R (joinSites B y.1 p.1 p.2.1 i)) = _
    rw [scaled_joinSites]
    ring
  rw [tsum_congr h1, tsum_mul_left, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK0 _), mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_label_le (h := fun z : Option B → Space => f (joinSpace B z (scaledSite R p.1) fun o => scaledSite R (p.2.1 o))) e _ hE hEs hEa (fun z c => test_shift hf.1 z _ _ c) fun z z' => ?_) (mul_nonneg (hK0 _) (abs_nonneg _))
  exact (hf.1.2 _ _).trans (left_lipschitz hB z z' _ _)

/-- `|∫ f d𝒥_B(μ,E)| ≤ 3 ‖E‖_Lip |μ|`. -/
theorem join_right_le {B : Finset (Fin 6)} {a : (Option B → Site) → ℝ} {b : (Option (Bᶜ : Finset (Fin 6)) → Site) → ℝ} {i₀ : Fin 6} (h₀ : i₀ ∈ B) (hB : #(Bᶜ : Finset (Fin 6)) = 3)
    (e : Option (Bᶜ : Finset (Fin 6)) ≃ Fin m) (hE : lipNorm R E < ⊤) (hEs : Shift E) (hEb : ∀ x, E (x ∘ e.symm) = b x) (hs : Shift b)
    (ha : Summable fun y : Pin (some ⟨i₀, h₀⟩ : Option B) => a y.1) (hb : Summable fun u : Pin (none : Option (Bᶜ : Finset (Fin 6))) => b u.1) (hf : IsLipschitzTest f ∧ ∀ z, |f z| ≤ 1) :
    |∑' x : Pin i₀, joinShape R B a b x.1 * f fun i => scaledSite R (x.1 i)| ≤ 3 * (lipNorm R E).toReal * ∑' y : Pin (some ⟨i₀, h₀⟩ : Option B), |a y.1| := by
  have hφ (x : Fin 6 → Site) : |f fun i => scaledSite R (x i)| ≤ 1 := hf.2 _
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  rw [(join_sum (φ := fun x => f fun i => scaledSite R (x i)) h₀ hs ha hb hφ).2]
  have hT := summable_joinTerm (R := R) (φ := fun x => f fun i => scaledSite R (x i)) h₀ ha hb hφ
  have hT2 : Summable fun p => joinTerm R B a b (fun x => f fun i => scaledSite R (x i)) h₀ (Equiv.prodAssoc _ Site (Pin (none : Option (Bᶜ : Finset (Fin 6)))) p) :=
    (Equiv.prodAssoc _ _ _).summable_iff.2 hT
  rw [← (Equiv.prodAssoc _ _ _).tsum_eq, hT2.tsum_prod]
  have hg := (Coupling.hasSum_mul_pair ha.abs.hasSum (hasSum_kernel R)).mul_left (3 * (lipNorm R E).toReal)
  rw [mul_one] at hg
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hg fun p => ?_
  have h1 (u : Pin (none : Option (Bᶜ : Finset (Fin 6)))) : joinTerm R B a b (fun x => f fun i => scaledSite R (x i)) h₀ ((Equiv.prodAssoc _ _ _) (p, u)) =
      a p.1.1 * smoothingKernel R p.2 * (b u.1 * (fun z : Option (Bᶜ : Finset (Fin 6)) → Space => f (joinSpace B (fun o => scaledSite R (p.1.1 o)) (scaledSite R p.2) fun o => z o - z none))
        fun o => scaledSite R (u.1 o)) := by
    change smoothingKernel R p.2 * (a p.1.1 * b u.1) * f (fun i => scaledSite R (joinSites B p.1.1 p.2 u.1 i)) = _
    have h2 : (fun o => scaledSite R (u.1 o) - scaledSite R (u.1 none)) = fun o => scaledSite R (u.1 o) := by
      funext o
      rw [← scaled_sub, u.2, sub_zero]
    rw [scaled_joinSites]
    simp only [h2]
    ring
  rw [tsum_congr h1, tsum_mul_left, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK0 _), mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_label_le
    (h := fun z : Option (Bᶜ : Finset (Fin 6)) → Space => f (joinSpace B (fun o => scaledSite R (p.1.1 o)) (scaledSite R p.2) fun o => z o - z none)) e _ hE hEs hEb (fun z c => ?_) fun z z' => ?_) (mul_nonneg (abs_nonneg _) (hK0 _))
  · simp only [add_sub_add_right_eq_sub]
  · exact (hf.1.2 _ _).trans (right_lipschitz hB _ _ z z')

end Join

end Phi44Eps.Proofs.Present
