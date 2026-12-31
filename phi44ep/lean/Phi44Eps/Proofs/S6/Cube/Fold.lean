module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Defs.S6.Signs
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.Signs.Normalisation
import Phi44Eps.Proofs.S6.Cube.RandomSets
import Phi44Eps.Proofs.S6.Cube.Volume
import Phi44Eps.Proofs.S6.Folding.Proof

/-!
# Folding for finite ferromagnets

Paper `paper/phi44eps.tex`, lines 1586–1615, for one reflection. Lemma 6.7 is a statement about signs. Here it is extended to every finite ferromagnet: there is a random set `𝒢 ⊂ P` of sites with
`E[G^-_𝒢(u,v)] ≤ E[φ(u)φ(v)] - E[φ(u)φ(τv)]` for all `u, v ∈ P`, and the probability that `y` is not in `𝒢` is at most the number (e.bubble.fold2) for `𝒴 = {y}`.

* Ising model: the signs with the matrix `bJ`.
* `g < ∞`: a site is *good* if all its signs are in the random set of the blocks. For large `N` both bounds hold with an error `δ`, since there are finitely many sets of sites (line 1614);
  `exists_expect_le` removes the error.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CubeSet

variable {V : Type} [Fintype V] {J : Matrix V V ℝ} {τ : V → V} {P : Finset V}

/-- The number (e.bubble.fold2) for the set `{y}`. -/
@[expose] noncomputable def foldLoss [DecidableEq V] (μ : Measure (V → ℝ)) (J : Matrix V V ℝ) (τ : V → V) (P : Finset V) (y : V) : ℝ :=
  2 * (∑ v ∈ Pᶜ, J y v * (pairMoment μ y v + pairMoment μ (τ y) v) + ∑ v ∈ P \ {y}, J y v * pairMoment μ y (τ v))

omit [Fintype V] in
/-- The folded matrix is a ferromagnet on every subset of the half `P`. -/
theorem isFerromagnetic_folded (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {U : Finset V} (hU : U ⊆ P) :
    IsFerromagnetic fun u v : U => foldedMatrix J τ u v := by
  refine ⟨Matrix.IsSymm.ext fun u v => ?_, fun u v huv => h.nonneg u (hU u.2) v (hU v.2) fun e => huv (Subtype.ext e)⟩
  have h1 : J v (τ u) = J u (τ v) := by
    rw [← h.map_eq, h.involutive, hJ.1.apply]
  simp only [foldedMatrix, h1, hJ.1.apply]

private theorem pairMoment_ising {X : Type} [Fintype X] {b : ℝ} (hb : 0 < b) (K : Matrix X X ℝ) (x y : X) :
    pairMoment (ferroLaw ⊤ b K 0) x y = b * pairMoment (ferroLaw ⊤ 1 (b • K) 0) x y := by
  rw [(isingNormalisation X b hb K 0).2, smul_zero, pairMoment, pairMoment,
    integral_map (by fun_prop : Measurable fun (σ : X → ℝ) x => √b * σ x).aemeasurable (by fun_prop : Measurable fun φ : X → ℝ => φ x * φ y).aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  linear_combination (σ x * σ y) * Real.mul_self_sqrt hb.le

private theorem signs_param : IsFerroParam ⊤ 1 := ⟨ENNReal.zero_lt_top, fun _ => one_pos⟩

private theorem integrable_pair (hJ : IsFerromagnetic J) (p q : V) : Integrable (fun σ : V → ℝ => σ p * σ q) (ferroLaw ⊤ 1 J 0) := by
  have := Convergence.integrable_monomial ((correlationInequalitiesGriffiths V ⊤).1 1 _ signs_param hJ).1 ![p, q]
  simpa [Fin.prod_univ_two] using this

private theorem ferroExpect_fold (hJ : IsFerromagnetic J) (u v : V) :
    ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v) = pairMoment (ferroLaw ⊤ 1 J 0) u v + pairMoment (ferroLaw ⊤ 1 J 0) (τ u) v := by
  simp only [ferroExpect, add_mul]
  exact integral_add (integrable_pair hJ _ _) (integrable_pair hJ _ _)

/-- The Ising model. -/
private theorem exists_fold_ising [DecidableEq V] {b : ℝ} (hb : 0 < b) (hJ : IsFerromagnetic J) (h : IsFolding J τ P) :
    ∃ 𝒢 : RandomSubset P,
      (∀ u ∈ P, ∀ v ∈ P, 𝒢.expect (fun U => ferroTwoPointOn ⊤ b (foldedMatrix J τ) U u v) ≤
        pairMoment (ferroLaw ⊤ b J 0) u v - pairMoment (ferroLaw ⊤ b J 0) u (τ v)) ∧
      ∀ y ∈ P, 𝒢.prob (fun U => y ∉ U) ≤ foldLoss (ferroLaw ⊤ b J 0) J τ P y := by
  have hJ' : IsFerromagnetic (b • J) := ⟨hJ.1.smul b, fun x y hxy => mul_nonneg hb.le (hJ.2 x y hxy)⟩
  have h' : IsFolding (b • J) τ P := by
    refine ⟨h.involutive, fun x y => congrArg (b * ·) (h.map_eq x y), h.not_mem_of_mem, h.fixed, fun x hx y hy hxy => ?_⟩
    have := mul_nonneg hb.le (h.nonneg x hx y hy hxy)
    simpa only [foldedMatrix, Matrix.smul_apply, smul_eq_mul, mul_sub] using this
  obtain ⟨𝒢, h1, h2⟩ := folding V (b • J) τ P hJ' h'
  have hK : foldedMatrix (b • J) τ = b • foldedMatrix J τ := by
    funext u v
    simp only [foldedMatrix, Matrix.smul_apply, smul_eq_mul, mul_sub]
  have hon (U : Finset V) (u v : V) : ferroTwoPointOn ⊤ b (foldedMatrix J τ) U u v = b * ferroTwoPointOn ⊤ 1 (foldedMatrix (b • J) τ) U u v := by
    by_cases hm : u ∈ U ∧ v ∈ U
    · rw [ferroTwoPointOn_of_mem _ _ _ hm.1 hm.2, ferroTwoPointOn_of_mem _ _ _ hm.1 hm.2, hK]
      exact pairMoment_ising hb (fun u v : U => foldedMatrix J τ u v) _ _
    · rw [ferroTwoPointOn_of_not_mem _ _ _ hm, ferroTwoPointOn_of_not_mem _ _ _ hm, mul_zero]
  refine ⟨𝒢, fun u hu v hv => le_of_eq ?_, fun y hy => ?_⟩
  · have h3 := h1 u hu v hv
    simp only [RandomSubset.expect] at h3 ⊢
    simp only [hon, pairMoment_ising hb J, ← mul_sub]
    rw [← show _ = pairMoment (ferroLaw ⊤ 1 (b • J) 0) u v - pairMoment (ferroLaw ⊤ 1 (b • J) 0) u (τ v) from h3, mul_sum]
    exact sum_congr rfl fun U _ => mul_left_comm _ _ _
  · have h3 := h2 {y} (singleton_subset_iff.2 hy)
    simp only [singleton_subset_iff, sum_singleton, ferroExpect_fold hJ'] at h3
    refine h3.trans_eq ?_
    rw [foldLoss]
    simp only [pairMoment_ising hb J, Matrix.smul_apply, smul_eq_mul]
    refine congrArg (2 * ·) (congrArg₂ (· + ·) (sum_congr rfl fun v _ => by ring) (sum_congr rfl fun v _ => ?_))
    change b * J y v * pairMoment (ferroLaw ⊤ 1 (b • J) 0) y (τ v) = _
    ring

/-! ### Blocks of signs -/

section Blocks

variable [DecidableEq V] {g : ℝ≥0∞}

private theorem isFerromagnetic_block {X : Type} [Fintype X] [DecidableEq X] {K : Matrix X X ℝ} (hK : IsFerromagnetic K) {N : ℕ}
    (h : ∀ p q, 0 ≤ blockMatrix g K N p q) : IsFerromagnetic (blockMatrix g K N) := by
  refine ⟨Matrix.IsSymm.ext fun p q => ?_, fun p q _ => h p q⟩
  simp only [blockMatrix, hK.1.apply, eq_comm]

omit [Fintype V] in
/-- On `P` the folded blocks are the blocks of the folded matrix. -/
private theorem folded_block (h : IsFolding J τ P) {N : ℕ} {p q : V × Fin N} (hp : p.1 ∈ P) (hq : q.1 ∈ P) :
    foldedMatrix (blockMatrix g J N) (fun p => (τ p.1, p.2)) p q = blockMatrix g (foldedMatrix J τ) N p q := by
  have hne : p.1 ≠ τ q.1 := fun e => h.not_mem_of_mem _ hq (e ▸ hp)
  simp only [foldedMatrix, blockMatrix, ite_eq_right hne]
  ring

/-- For large `N` the involution `(x,a) ↦ (τx,a)` folds the blocks of signs. -/
private theorem isFolding_blocks (h0 : 0 < g) (hg : g < ⊤) (hJ : IsFerromagnetic J) (h : IsFolding J τ P) :
    ∀ᶠ N : ℕ in atTop, IsFerromagnetic (blockMatrix g J N) ∧
      IsFolding (blockMatrix g J N) (fun p => (τ p.1, p.2)) (P ×ˢ (univ : Finset (Fin N))) := by
  have hdiag : IsFerromagnetic (Matrix.diagonal fun x => J x x - J x (τ x)) :=
    ⟨Matrix.isSymm_diagonal _, fun x y hxy => by rw [Matrix.diagonal_apply_ne _ hxy]⟩
  filter_upwards [(signApproximation V g 1 h0 hg J hJ).1, (signApproximation V g 1 h0 hg _ hdiag).1] with N hN hN'
  refine ⟨isFerromagnetic_block hJ hN, ?_, fun p q => ?_, fun p hp hp' => ?_, fun p hp hp' => ?_, fun p hp q hq hpq => ?_⟩
  · exact fun p => Prod.ext (h.involutive p.1) rfl
  · simp only [blockMatrix, h.map_eq, h.involutive.injective.eq_iff]
  · exact h.not_mem_of_mem p.1 (mem_product.1 hp).1 (mem_product.1 hp').1
  · refine Prod.ext (h.fixed p.1 (fun hm => hp ?_) fun hm => hp' ?_) rfl
    · exact mem_product.2 ⟨hm, mem_univ _⟩
    · exact mem_product.2 ⟨hm, mem_univ _⟩
  · have hp1 := (mem_product.1 hp).1
    have hq1 := (mem_product.1 hq).1
    rw [folded_block h hp1 hq1]
    by_cases e : p.1 = q.1
    · have := hN' p q
      simp only [blockMatrix, e, ite_true, Matrix.diagonal_apply_eq] at this
      simpa only [blockMatrix, foldedMatrix, e, ite_true] using this
    · simp only [blockMatrix, ite_eq_right e, zero_add]
      exact mul_nonneg (sq_nonneg (blockScale g N)) (h.nonneg _ hp1 _ hq1 e)

/-- `E[φ_N(x)φ_N(y)]` as a sum over the signs at the two sites. -/
private noncomputable def blockMoment {X : Type} [Fintype X] [DecidableEq X] (g : ℝ≥0∞) (K : Matrix X X ℝ) (N : ℕ) (x y : X) : ℝ :=
  blockScale g N ^ 2 * ∑ a, ∑ c, pairMoment (ferroLaw ⊤ 1 (blockMatrix g K N) 0) (x, a) (y, c)

private theorem integral_blockSpin {X : Type} [Fintype X] [DecidableEq X] {K : Matrix X X ℝ} {N : ℕ} (hN : IsFerromagnetic (blockMatrix g K N)) (x y : X) :
    ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂blockSignLaw g K 0 N = blockMoment g K N x y := by
  have hlaw : blockSignLaw g K 0 N = ferroLaw ⊤ 1 (blockMatrix g K N) 0 := by
    unfold blockSignLaw
    congr 1
    funext p
    simp
  have hsum (σ : X × Fin N → ℝ) : signBlockSpin g N σ x * signBlockSpin g N σ y = blockScale g N ^ 2 * ∑ a, ∑ c, σ (x, a) * σ (y, c) := by
    rw [← sum_mul_sum, signBlockSpin, signBlockSpin]
    ring
  simp only [hlaw, hsum]
  rw [blockMoment, integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => integrable_pair hN _ _]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [integral_finsetSum _ fun c _ => integrable_pair hN _ _]
  rfl

/-- The two-point functions of the blocks converge. -/
private theorem tendsto_blockMoment {X : Type} [Fintype X] [DecidableEq X] {K : Matrix X X ℝ} (h0 : 0 < g) (hg : g < ⊤) (b : ℝ) (hK : IsFerromagnetic K) (x y : X) :
    Tendsto (fun N : ℕ => blockMoment g K N x y) atTop (𝓝 (pairMoment (ferroLaw g b K 0) x y)) := by
  have hlim : Tendsto (fun N : ℕ => ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂blockSignLaw g K 0 N) atTop
      (𝓝 (pairMoment (ferroLaw g b K 0) x y)) := by
    refine ((signApproximation X g b h0 hg K hK).2 0 (fun φ => φ x * φ y) (by fun_prop) ⟨2, fun φ => ?_⟩).2.2
    have hx : |φ x| ≤ ∑ z, |φ z| := single_le_sum (f := fun z => |φ z|) (fun _ _ => abs_nonneg _) (mem_univ x)
    have hy : |φ y| ≤ ∑ z, |φ z| := single_le_sum (f := fun z => |φ z|) (fun _ _ => abs_nonneg _) (mem_univ y)
    have h1 : ∑ z, |φ z| ≤ Real.exp (∑ z, |φ z|) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc |φ x * φ y| = |φ x| * |φ y| := abs_mul _ _
      _ ≤ Real.exp (∑ z, |φ z|) * Real.exp (∑ z, |φ z|) :=
        mul_le_mul (hx.trans h1) (hy.trans h1) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * ∑ z, |φ z|) := by rw [← Real.exp_add, two_mul]
      _ ≤ 2 * Real.exp (2 * ∑ z, |φ z|) := le_mul_of_one_le_left (Real.exp_pos _).le one_le_two
  refine hlim.congr' ?_
  filter_upwards [(signApproximation X g b h0 hg K hK).1] with N hN
  exact integral_blockSpin (isFerromagnetic_block hK hN) x y

/-- The good sites: all signs at the site are in `U`. -/
private def goodSites (P : Finset V) (N : ℕ) (U : Finset (V × Fin N)) : Finset V := P.filter fun x => ∀ a, (x, a) ∈ U

omit [Fintype V] in
private theorem goodSites_subset (P : Finset V) (N : ℕ) (U : Finset (V × Fin N)) : goodSites P N U ⊆ P := filter_subset _ _

/-- For large `N` the two-point function on the good sites is at most that of the signs, up to `δ` (e.bubble.dominate, line 1606). -/
private theorem eventually_dominate {b : ℝ} (h0 : 0 < g) (hg : g < ⊤) (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ U ⊆ P ×ˢ (univ : Finset (Fin N)), ∀ u v : V, ferroTwoPointOn g b (foldedMatrix J τ) (goodSites P N U) u v ≤
      blockScale g N ^ 2 * ∑ a, ∑ c, ferroTwoPointOn ⊤ 1 (foldedMatrix (blockMatrix g J N) fun p => (τ p.1, p.2)) U (u, a) (v, c) + δ := by
  have h1 : ∀ᶠ N : ℕ in atTop, ∀ W ∈ P.powerset, ∀ u v : W,
      IsFerromagnetic (blockMatrix g (fun u v : W => foldedMatrix J τ u v) N) ∧
      pairMoment (ferroLaw g b (fun u v : W => foldedMatrix J τ u v) 0) u v ≤ blockMoment g (fun u v : W => foldedMatrix J τ u v) N u v + δ := by
    refine (eventually_all_finset _).2 fun W hW => eventually_all.2 fun u => eventually_all.2 fun v => ?_
    have hF := isFerromagnetic_folded hJ h (mem_powerset.1 hW)
    filter_upwards [(signApproximation W g b h0 hg _ hF).1, (tendsto_blockMoment h0 hg b hF u v).eventually_const_lt (sub_lt_self _ hδ)] with N hN hN'
    exact ⟨isFerromagnetic_block hF hN, by linarith⟩
  filter_upwards [h1, isFolding_blocks h0 hg hJ h] with N hN hN' U hU u v
  have hFU := isFerromagnetic_folded hN'.1 hN'.2 hU
  by_cases hm : u ∈ goodSites P N U ∧ v ∈ goodSites P N U
  · rw [ferroTwoPointOn_of_mem _ _ _ hm.1 hm.2]
    have hW : goodSites P N U ⊆ P := goodSites_subset P N U
    obtain ⟨h2, h3⟩ := hN _ (mem_powerset.2 hW) ⟨u, hm.1⟩ ⟨v, hm.2⟩
    refine h3.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun c _ => ?_) (sq_nonneg _)) δ)
    have hin (p : goodSites P N U × Fin N) : ((p.1 : V), p.2) ∈ U := (mem_filter.1 p.1.2).2 p.2
    rw [ferroTwoPointOn_of_mem _ _ _ (hin (⟨u, hm.1⟩, a)) (hin (⟨v, hm.2⟩, c))]
    refine pairMoment_embedding_le signs_param h2 hFU (e := fun p => (⟨((p.1 : V), p.2), hin p⟩ : U)) (fun p q e => ?_) (fun p q => ?_) _ _
    · have e' : ((p.1 : V), p.2) = ((q.1 : V), q.2) := congrArg Subtype.val e
      exact Prod.ext (Subtype.ext (Prod.mk.inj e').1) (Prod.mk.inj e').2
    · rw [folded_block h (hW p.1.2) (hW q.1.2)]
      simp only [blockMatrix, Subtype.ext_iff, le_refl]
  · rw [ferroTwoPointOn_of_not_mem _ _ _ hm]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ => sum_nonneg fun c _ => ferroTwoPointOn_nonneg signs_param hFU _ _)) hδ.le

/-- The number (e.bubble.fold2) for the signs at the site `y` (line 1596). -/
private theorem loss_blocks {N : ℕ} (hN : IsFerromagnetic (blockMatrix g J N)) {y : V} (hy : y ∈ P) :
    2 * ∑ u ∈ ({y} : Finset V) ×ˢ (univ : Finset (Fin N)),
      (∑ v ∈ (P ×ˢ (univ : Finset (Fin N)))ᶜ, blockMatrix g J N u v * ferroExpect ⊤ 1 (blockMatrix g J N) 0 (fun σ => (σ u + σ (τ u.1, u.2)) * σ v) +
        ∑ v ∈ (P ×ˢ (univ : Finset (Fin N))) \ ({y} ×ˢ (univ : Finset (Fin N))), blockMatrix g J N u v * signTwoPoint (blockMatrix g J N) u (τ v.1, v.2)) =
      2 * (∑ v ∈ Pᶜ, J y v * (blockMoment g J N y v + blockMoment g J N (τ y) v) + ∑ v ∈ P \ {y}, J y v * blockMoment g J N y (τ v)) := by
  have e1 : (P ×ˢ (univ : Finset (Fin N)))ᶜ = Pᶜ ×ˢ univ := by ext p; simp
  have e2 : (P ×ˢ (univ : Finset (Fin N))) \ ({y} ×ˢ univ) = (P \ {y}) ×ˢ univ := by
    ext p
    rw [Finset.mem_sdiff, mem_product, mem_product, mem_product, Finset.mem_sdiff]
    simp only [mem_univ, and_true]
  have e3 (v : V) (hv : v ≠ y) (a c : Fin N) : blockMatrix g J N (y, a) (v, c) = blockScale g N ^ 2 * J y v := by
    simp only [blockMatrix, ite_eq_right hv.symm, zero_add]
  have hne {v : V} (hv : v ∈ Pᶜ) : v ≠ y := fun e => mem_compl.1 hv (e ▸ hy)
  have hne' {v : V} (hv : v ∈ P \ {y}) : v ≠ y := fun e => (mem_sdiff.1 hv).2 (mem_singleton.2 e)
  rw [e1, e2, sum_product, sum_singleton, sum_add_distrib]
  congr 2
  · simp only [sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    simp only [e3 v (hne hv)]
    have e4 (a c : Fin N) := ferroExpect_fold (τ := fun p : V × Fin N => (τ p.1, p.2)) hN (y, a) (v, c)
    simp only [e4, blockMoment]
    rw [← mul_add, ← sum_add_distrib]
    simp only [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  · simp only [sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    simp only [e3 v (hne' hv), blockMoment, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    change _ * pairMoment (ferroLaw ⊤ 1 (blockMatrix g J N) 0) (y, a) (τ v, c) = _
    ring

/-- Quartic spins, with an error `δ`. -/
private theorem exists_fold_approx {b : ℝ} (h0 : 0 < g) (hg : g < ⊤) (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ 𝒢 : RandomSubset P,
      (∀ u ∈ P, ∀ v ∈ P, 𝒢.expect (fun U => ferroTwoPointOn g b (foldedMatrix J τ) U u v) ≤
        pairMoment (ferroLaw g b J 0) u v - pairMoment (ferroLaw g b J 0) u (τ v) + δ) ∧
      ∀ y ∈ P, 𝒢.prob (fun U => y ∉ U) ≤ foldLoss (ferroLaw g b J 0) J τ P y + δ := by
  have hδ2 := half_pos hδ
  have ht (x y : V) := tendsto_blockMoment h0 hg b hJ x y
  have h1 : ∀ᶠ N : ℕ in atTop, ∀ u v : V, blockMoment g J N u v - blockMoment g J N u (τ v) <
      pairMoment (ferroLaw g b J 0) u v - pairMoment (ferroLaw g b J 0) u (τ v) + δ / 2 :=
    eventually_all.2 fun u => eventually_all.2 fun v => ((ht u v).sub (ht u (τ v))).eventually_lt_const (lt_add_of_pos_right _ hδ2)
  have h2 : ∀ᶠ N : ℕ in atTop, ∀ y : V,
      2 * (∑ v ∈ Pᶜ, J y v * (blockMoment g J N y v + blockMoment g J N (τ y) v) + ∑ v ∈ P \ {y}, J y v * blockMoment g J N y (τ v)) <
        foldLoss (ferroLaw g b J 0) J τ P y + δ := by
    refine eventually_all.2 fun y => Tendsto.eventually_lt_const (lt_add_of_pos_right _ hδ) ?_
    exact ((tendsto_finsetSum _ fun v _ => ((ht y v).add (ht (τ y) v)).const_mul _).add (tendsto_finsetSum _ fun v _ => (ht y (τ v)).const_mul _)).const_mul 2
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := (h1.and (h2.and ((eventually_dominate (b := b) h0 hg hJ h hδ2).and (isFolding_blocks h0 hg hJ h)))).exists
  obtain ⟨𝒢, h𝒢1, h𝒢2⟩ := folding (V × Fin N) (blockMatrix g J N) _ _ hN4.1 hN4.2
  refine ⟨mapSet 𝒢 (goodSites P N) fun U _ => goodSites_subset P N U, fun u hu v hv => ?_, fun y hy => ?_⟩
  · rw [expect_mapSet]
    refine (RandomSubset.expect_mono 𝒢 fun U hU => hN3 U hU u v).trans ?_
    have e : 𝒢.expect (fun U => blockScale g N ^ 2 * ∑ a, ∑ c, ferroTwoPointOn ⊤ 1 (foldedMatrix (blockMatrix g J N) fun p => (τ p.1, p.2)) U (u, a) (v, c) + δ / 2) =
        blockMoment g J N u v - blockMoment g J N u (τ v) + δ / 2 := by
      have e1 (a c : Fin N) := h𝒢1 (u, a) (mem_product.2 ⟨hu, mem_univ a⟩) (v, c) (mem_product.2 ⟨hv, mem_univ c⟩)
      have e2 : blockMoment g J N u v - blockMoment g J N u (τ v) = blockScale g N ^ 2 * ∑ a, ∑ c,
          𝒢.expect (fun U => ferroTwoPointOn ⊤ 1 (foldedMatrix (blockMatrix g J N) fun p => (τ p.1, p.2)) U (u, a) (v, c)) := by
        simp only [e1, sum_sub_distrib, mul_sub]
        rfl
      rw [e2]
      simp only [RandomSubset.expect, mul_add, sum_add_distrib, ← sum_mul, 𝒢.sum_eq_one, one_mul]
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun U _ => by ring
    rw [e]
    linarith [hN1 u v]
  · have hY : ({y} : Finset V) ×ˢ (univ : Finset (Fin N)) ⊆ P ×ˢ univ := product_subset_product_left (singleton_subset_iff.2 hy)
    refine le_trans (le_of_eq ?_) ((h𝒢2 _ hY).trans ((loss_blocks hN4.1 hy).trans_le (hN2 y).le))
    unfold RandomSubset.prob
    rw [expect_mapSet]
    refine congrArg _ (funext fun U => ?_)
    have e : y ∉ goodSites P N U ↔ ¬ ({y} : Finset V) ×ˢ (univ : Finset (Fin N)) ⊆ U := by
      refine not_congr ⟨fun hg p hp => ?_, fun hs => mem_filter.2 ⟨hy, fun a => hs (by simp)⟩⟩
      have hp1 : p.1 = y := mem_singleton.1 (mem_product.1 hp).1
      have := (mem_filter.1 hg).2 p.2
      rwa [← hp1] at this
    by_cases hc : ({y} : Finset V) ×ˢ (univ : Finset (Fin N)) ⊆ U
    · exact (ite_eq_right fun h => e.1 h hc).trans (ite_eq_right (not_not.2 hc)).symm
    · exact (ite_eq_left (e.2 hc)).trans (ite_eq_left hc).symm

end Blocks

/-- **Folding of a finite ferromagnet.** One random set of sites serves all `u`, `v` and `y`. -/
theorem exists_fold [DecidableEq V] {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (h : IsFolding J τ P) :
    ∃ 𝒢 : RandomSubset P,
      (∀ u ∈ P, ∀ v ∈ P, 𝒢.expect (fun U => ferroTwoPointOn g b (foldedMatrix J τ) U u v) ≤
        pairMoment (ferroLaw g b J 0) u v - pairMoment (ferroLaw g b J 0) u (τ v)) ∧
      ∀ y ∈ P, 𝒢.prob (fun U => y ∉ U) ≤ foldLoss (ferroLaw g b J 0) J τ P y := by
  classical
  rcases eq_or_ne g ⊤ with rfl | hg
  · exact exists_fold_ising (hgb.2 rfl) hJ h
  let F : (P × P) ⊕ P → Finset V → ℝ :=
    Sum.elim (fun q U => ferroTwoPointOn g b (foldedMatrix J τ) U q.1 q.2) fun y U => if ↑y ∈ U then 0 else 1
  let c : (P × P) ⊕ P → ℝ :=
    Sum.elim (fun q => pairMoment (ferroLaw g b J 0) q.1 q.2 - pairMoment (ferroLaw g b J 0) q.1 (τ q.2)) fun y => foldLoss (ferroLaw g b J 0) J τ P y
  obtain ⟨𝒢, h𝒢⟩ := exists_expect_le (S := P) F c fun δ hδ => by
    obtain ⟨𝒢, h1, h2⟩ := exists_fold_approx (b := b) hgb.1 (lt_top_iff_ne_top.2 hg) hJ h hδ
    refine ⟨𝒢, Sum.rec (fun q => h1 _ q.1.2 _ q.2.2) fun y => ?_⟩
    have := h2 y y.2
    rwa [prob_not_mem] at this
  refine ⟨𝒢, fun u hu v hv => h𝒢 (.inl (⟨u, hu⟩, ⟨v, hv⟩)), fun y hy => ?_⟩
  rw [prob_not_mem]
  exact h𝒢 (.inr ⟨y, hy⟩)

end Phi44Eps.Proofs.CubeSet
