module

public import SigmaModel.Statements.Stiff.ScaledParts
import SigmaModel.Proofs.Stiff.PolePolynomials.Tensor
import SigmaModel.Proofs.Stiff.PolePolynomials.Jets
import SigmaModel.Proofs.Stiff.RegularChartIdentity.Proof
import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `PolePolynomials` (P2:L2712–2716) from `PoleCoreJets`

The term of degree `j` of the part without the area terms is the diagonal of the `j`-th Fréchet
derivative at the pole, hence the tensor polynomial of its values on the coordinate directions.
`PoleCoreJets` at the fine coordinate zero (where the cutoff loss and the site weight are one)
bounds the tensor by the decay between any two of its labels, and `csum_dl_tensorPoly_le` sums it.
The term of degree seven vanishes because the part without the area terms is even near the pole.
-/

open Filter Finset MvPolynomial SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
  SigmaModel.EuclidRecursion SigmaModel.GaussianFreeEnergy
open scoped Topology Nat ContDiff

namespace SigmaModel.PolePolynomials

variable {g : Grid} {d : ℕ}

/-! ## Parity -/

/-- The part without the area terms is even along every line through the pole, so that its odd
terms vanish. -/
private theorem coreTerm_seven (D : ConditionalData g d) (hτ : 0 < D.tests.τ)
    (hP : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hrot : ∀ a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig a q) = D.incoming.U q)
    (v : g.Y → Amb d) (z : EuclidCoords g.X d) : D.coreTerm 7 v z = 0 := by
  set f : ℝ → ℝ := fun s => D.poleCore (s • v) (s • z) with hf
  set H := RegularChartIdentity.potential D.incoming.U (g.Q D.φ) (d := d) with hH
  set γ : ℝ → (g.X → Amb d) × (g.Y → Amb d) := fun s =>
    s • RegularChartIdentity.path (g.P D.φ D.incoming.K) v (euclidSite z) (s ^ 2) with hγ
  have hfH : f =ᶠ[𝓝 0] fun s => H (γ s) := RegularChartIdentity.poleCore_eq D hτ hP v z
  have hodd (s : ℝ) : γ (-s) = -γ s := by
    simp only [hγ, neg_sq, neg_smul]
  have hγ0 : Tendsto γ (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ =>
        RegularChartIdentity.path (g.P D.φ D.incoming.K) v (euclidSite z) (s ^ 2)) 0 := by
      have h := (RegularChartIdentity.contDiffAt_path (g.P D.φ D.incoming.K) v hP
        (euclidSite z) 0).continuousAt
      exact ContinuousAt.comp (f := fun s : ℝ => s ^ 2) (x := 0)
        (by simpa using h) (continuous_pow 2).continuousAt
    have h := (tendsto_id (α := ℝ) (x := 𝓝 0)).smul hc.tendsto
    rw [zero_smul] at h
    exact h
  have heven : (fun s => f (-s)) =ᶠ[𝓝 0] f := by
    have h1 := hγ0.eventually (RegularChartIdentity.potential_even (d := d)
      (Q := g.Q D.φ) hτ hrot)
    have h2 : (fun s => f (-s)) =ᶠ[𝓝 0] fun s => H (γ (-s)) :=
      (show Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) from
        continuous_neg.tendsto' 0 0 neg_zero).eventually hfH
    filter_upwards [h1, h2, hfH] with s h1 h2 h3
    rw [h2, h3, hodd]
    exact h1
  have h7 : iteratedDeriv 7 f 0 = 0 := by
    have h := heven.iteratedDeriv_eq 7
    rw [iteratedDeriv_comp_neg, neg_zero] at h
    have h' : (-1 : ℝ) ^ 7 = -1 := by norm_num
    rw [h', neg_smul, one_smul] at h
    linarith
  rw [ConditionalData.coreTerm, ← iteratedDeriv_eq_iteratedFDeriv, ← hf, h7, zero_div]

/-! ## The terms as tensor polynomials -/

private abbrev Var (g : Grid) (d : ℕ) := (g.Y × Fin d) ⊕ EuclidCoord g.X d

private noncomputable abbrev core (D : ConditionalData g d) :
    (g.Y × Fin d → ℝ) → EuclidCoords g.X d → ℝ :=
  fun θ z => D.poleCore (coordField θ) z

/-- The coefficients of the term of degree `j`. -/
private noncomputable def coeffs (D : ConditionalData g d) (j : ℕ) (I : Fin j → Var g d) : ℝ :=
  iteratedFDeriv ℝ j (Function.uncurry (core D)) 0 (fun m => jetDirection (I m)) / j !

private theorem sum_jetDirection {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {d : ℕ} (θ : κ → ℝ) (y : EuclidCoords ι d) :
    ∑ s, Sum.elim θ y s • jetDirection (ι := ι) (d := d) s = (θ, y) := by
  rw [Fintype.sum_sum_type]
  refine Prod.ext ?_ ?_
  · simp only [jetDirection, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.fst_sum,
      Prod.smul_fst, smul_zero, sum_const_zero, add_zero]
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  · simp only [jetDirection, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum,
      Prod.smul_snd, smul_zero, sum_const_zero, zero_add]
    funext k
    simp [Finset.sum_apply, Pi.single_apply]

private theorem coreTerm_eq_eval (D : ConditionalData g d) (j : ℕ)
    (h : ContDiffAt ℝ ∞ (Function.uncurry (core D)) 0) (θ : g.Y × Fin d → ℝ)
    (y : EuclidCoords g.X d) :
    D.coreTerm j (coordField θ) y = eval (Sum.elim θ y) (tensorPoly j (coeffs D j)) := by
  have hsm : ContDiffAt ℝ (j : ℕ) (Function.uncurry (core D)) 0 :=
    h.of_le (by exact_mod_cast le_top)
  have hline : (fun r : ℝ => D.poleCore (r • coordField θ) (r • y)) =
      fun r : ℝ => Function.uncurry (core D) (r • (θ, y)) := rfl
  have hsum : (fun _ : Fin j => ((θ, y) : (g.Y × Fin d → ℝ) × EuclidCoords g.X d)) =
      fun _ => ∑ s, Sum.elim θ y s • jetDirection s :=
    funext fun _ => (sum_jetDirection θ y).symm
  rw [ConditionalData.coreTerm, ← iteratedDeriv_eq_iteratedFDeriv, hline,
    RegularChartIdentity.iteratedDeriv_line _ hsm, hsum, ContinuousMultilinearMap.map_sum,
    eval_tensorPoly, sum_div]
  refine sum_congr rfl fun I _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, coeffs]
  ring

/-! ## The terms of the area -/

private noncomputable def normSq (x : g.X) : MvPolynomial (EuclidCoord g.X d) ℝ :=
  ∑ k : Fin d, X (x, k) ^ 2

private noncomputable def areaTwo (g : Grid) (d : ℕ) : MvPolynomial (EuclidCoord g.X d) ℝ :=
  C (1/2) * ∑ x : g.X, normSq x

private noncomputable def areaFour (g : Grid) (d : ℕ) : MvPolynomial (EuclidCoord g.X d) ℝ :=
  C (1/4) * ∑ x : g.X, normSq x ^ 2

private theorem eval_normSq (y : EuclidCoords g.X d) (x : g.X) :
    eval y (normSq x) = ‖euclidSite y x‖ ^ 2 := by
  rw [normSq, map_sum, EuclideanSpace.real_norm_sq_eq]
  simp only [map_pow, eval_X]
  rfl

private theorem eval_areaTwo (y : EuclidCoords g.X d) :
    eval y (areaTwo g d) = (∑ x, ‖euclidSite y x‖ ^ 2) / 2 := by
  rw [areaTwo, map_mul, eval_C, map_sum]
  simp only [eval_normSq]
  ring

private theorem eval_areaFour (y : EuclidCoords g.X d) :
    eval y (areaFour g d) = (∑ x, ‖euclidSite y x‖ ^ 4) / 4 := by
  rw [areaFour, map_mul, eval_C, map_sum]
  simp only [map_pow, eval_normSq, ← pow_mul]
  ring

private theorem degree_normSq (x : g.X) : (normSq (d := d) x).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun _ _ => (totalDegree_X_pow _ _).le

private theorem degree_areaTwo : (areaTwo g d).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun x _ => degree_normSq x

private theorem degree_areaFour : (areaFour g d).totalDegree ≤ 4 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun x _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (degree_normSq x))

private theorem pderiv_normSq (c : EuclidCoord g.X d) (x : g.X) :
    pderiv c (normSq x) = if x = c.1 then 2 * X c else 0 := by
  classical
  obtain ⟨x₀, k₀⟩ := c
  rw [normSq, map_sum]
  split_ifs with h
  · subst h
    rw [sum_eq_single k₀]
    · rw [pderiv_pow, pderiv_X_self]
      simp
    · intro k _ hk
      rw [pderiv_pow, pderiv_X_of_ne (by simpa using hk), mul_zero]
    · simp
  · refine sum_eq_zero fun k _ => ?_
    rw [pderiv_pow, pderiv_X_of_ne (by simp [h]), mul_zero]

private theorem csum_pderiv_areaTwo (c : EuclidCoord g.X d) :
    coefficientSum (pderiv c (areaTwo g d)) ≤ 1 := by
  classical
  have h : pderiv c (areaTwo g d) = X c := by
    rw [areaTwo, pderiv_C_mul, map_sum]
    simp only [pderiv_normSq, sum_ite_eq', mem_univ, ite_true]
    rw [← mul_assoc, ← map_ofNat (C : ℝ →+* MvPolynomial (EuclidCoord g.X d) ℝ), ← map_mul]
    norm_num
  rw [h, csum_X]

private theorem csum_pderiv_areaFour (c : EuclidCoord g.X d) :
    coefficientSum (pderiv c (areaFour g d)) ≤ d := by
  classical
  have h : pderiv c (areaFour g d) = normSq c.1 * X c := by
    have h1 (x : g.X) : pderiv c (normSq (d := d) x ^ 2) =
        if x = c.1 then 4 * (normSq x * X c) else 0 := by
      rw [pderiv_pow, pderiv_normSq]
      split_ifs
      · push_cast
        ring
      · rw [mul_zero]
    rw [areaFour, pderiv_C_mul, map_sum]
    simp only [h1, sum_ite_eq', mem_univ, ite_true]
    rw [← mul_assoc, ← map_ofNat (C : ℝ →+* MvPolynomial (EuclidCoord g.X d) ℝ), ← map_mul]
    norm_num
  rw [h, normSq, sum_mul]
  refine (csum_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ => ?_).trans_eq
    (by simp))
  refine (csum_mul_le _ _).trans ?_
  rw [csum_X, mul_one, sq]
  refine (csum_mul_le _ _).trans ?_
  rw [csum_X, mul_one]

/-! ## Polynomials in the coordinates alone -/

private theorem pderiv_inl_rename {κ ι : Type} (k : κ) (p : MvPolynomial ι ℝ) :
    pderiv (Sum.inl k) (rename (Sum.inr : ι → κ ⊕ ι) p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨i, -, hi⟩ := mem_image.1 (vars_rename _ _ h)
  exact Sum.inr_ne_inl hi

private theorem sub0_rename {κ ι : Type} (p : MvPolynomial ι ℝ) :
    sub0 (κ := κ) (rename Sum.inr p) = p := by
  rw [sub0, aeval_rename]
  exact aeval_X_left_apply p

private theorem polynomialJet_coords {κ ι : Type} (p : MvPolynomial ι ℝ) (c : ι) :
    polynomialJet (rename (Sum.inr : ι → κ ⊕ ι) p) [] [c] = pderiv c p := by
  rw [polynomialJet_coord, sub0_rename]

private theorem polynomialJet_params {κ ι : Type} (p : MvPolynomial ι ℝ) {J : List κ}
    (hJ : J ≠ []) : polynomialJet (rename (Sum.inr : ι → κ ⊕ ι) p) J [] = 0 := by
  obtain ⟨J', k, rfl⟩ := (List.eq_nil_or_concat J).resolve_left hJ
  rw [polynomialJet_param, List.concat_eq_append, List.map_append, dl_append]
  simp only [List.map_cons, List.map_nil, dl_cons, dl_nil, pderiv_inl_rename, dl_zero,
    map_zero]

private theorem polynomialJet_sub {κ ι : Type} (P Q : MvPolynomial (κ ⊕ ι) ℝ) (J : List κ)
    (C' : List ι) :
    polynomialJet (P - Q) J C' = polynomialJet P J C' - polynomialJet Q J C' := by
  change sub0 (dl (J.map Sum.inl ++ C'.map Sum.inr) (P - Q)) =
    sub0 (dl (J.map Sum.inl ++ C'.map Sum.inr) P) -
      sub0 (dl (J.map Sum.inl ++ C'.map Sum.inr) Q)
  rw [dl_sub, map_sub]

/-- The coefficient sum of a term of the action: the tensor polynomial minus its area term. -/
private theorem csum_term_le {Λ : Type*} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (lab : κ ⊕ ι → Λ) (dist : Λ → Λ → ℕ) {j : ℕ} (hj : j ≤ 6)
    (T : (Fin j → κ ⊕ ι) → ℝ) {K rate S A : ℝ} (hK : 0 ≤ K) (hrate : 0 ≤ rate) (hS : 1 ≤ S)
    (hA : 0 ≤ A)
    (hsum : ∀ y, ∑ e : ι, Real.exp (-(rate / 6) * dist y (lab (Sum.inr e))) ≤ S)
    (hT : ∀ I a b, |T I| ≤ K * Real.exp (-rate * dist (lab (I a)) (lab (I b))))
    (R : MvPolynomial ι ℝ) (hR : ∀ c, coefficientSum (pderiv c R) ≤ A)
    (J : List κ) (C' : List ι)
    (h : (J = [] ∧ C'.length = 1) ∨ (C' = [] ∧ 1 ≤ J.length ∧ J.length ≤ 6)) :
    coefficientSum (polynomialJet (tensorPoly j T - rename Sum.inr R) J C') ≤
      (6 : ℝ) ^ 6 * K * S ^ 6 + A := by
  rw [polynomialJet_sub]
  refine (csum_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hl : J.map Sum.inl ++ C'.map Sum.inr ≠ ([] : List (κ ⊕ ι)) := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_append, List.length_map, List.length_nil] at this
      rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
    exact csum_dl_tensorPoly_le lab dist hj T hK hrate hS hsum hT hl
  · rcases h with ⟨rfl, hC⟩ | ⟨rfl, hJ, -⟩
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hC
      rw [polynomialJet_coords]
      exact hR c
    · rw [polynomialJet_params R (List.ne_nil_of_length_pos hJ)]
      simpa [coefficientSum] using hA

/-! ## The decay of the coefficients -/

/-- P2:L2712–2716, from the derivatives at the pole of P2:L2708–2714. -/
public theorem proof_of (h : PoleCoreJets.Stmt) : PolePolynomials.Stmt := by
  intro d hd c B a hc hB ha trunc csp hcsp
  obtain ⟨rate, hrate, h⟩ := h d hd c B a hc hB ha trunc
  obtain ⟨L₀, hL₀, h⟩ := h csp hcsp
  refine ⟨L₀, hL₀, fun L hL hLc M hM => ?_⟩
  obtain ⟨C₀, τ₀, hC₀, hτ₀, hτ₁, h⟩ := h L hL hLc M hM
  obtain ⟨Bs, hBs, hmass⟩ := CompactMinimumComparison.fine_exp_mass
    (show 0 < rate / 6 by positivity) L
  set S : ℝ := 1 + d * Bs with hS
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (by positivity)
  refine ⟨(6 : ℝ) ^ 6 * C₀ * S ^ 6 + d + 1, τ₀, by positivity, hτ₀, hτ₁, ?_⟩
  intro g hgL hg D hφ htr hτ hττ hb hprec hquad M' p hM' hreg
  have hcore := h g hgL hg D hφ htr hτ hττ hb hprec hquad M' p hM' hreg
  have hP : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1 := hprec.2.2.2.2.1
  refine ⟨fun v z => coreTerm_seven D hτ hP hreg.2.1 v z, ?_⟩
  have hsm : ContDiffAt ℝ ∞ (Function.uncurry (core D)) 0 := (hcore 0).1
  set lab : Var g d → g.Y := Sum.elim (fun k => k.1) (fun e => g.index e.1) with hlab
  have hsum (Y : g.Y) :
      ∑ e : EuclidCoord g.X d, Real.exp (-(rate / 6) * siteDist Y (lab (Sum.inr e))) ≤ S := by
    simp only [hlab, Sum.elim_inr]
    rw [Fintype.sum_prod_type_right]
    refine (sum_le_sum fun _ _ => hmass g hg hgL Y).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_add_of_nonneg_left zero_le_one
  -- the coefficients decay between any two labels
  have hT (j : ℕ) (hj1 : 1 ≤ j) (hj8 : j ≤ 8) (I : Fin j → Var g d) (a₁ a₂ : Fin j) :
      |coeffs D j I| ≤ C₀ * Real.exp (-rate * siteDist (lab (I a₁)) (lab (I a₂))) := by
    set J := (List.ofFn I).filterMap Sum.getLeft? with hJ
    set C' := (List.ofFn I).filterMap Sum.getRight? with hC'
    have hperm : (List.ofFn I).Perm (J.map Sum.inl ++ C'.map Sum.inr) :=
      perm_lefts_rights (List.ofFn I)
    have hlen : J.length + C'.length = j := by
      simpa using hperm.length_eq.symm
    have hb := (hcore 0).2 J C' (by omega) (by omega)
    set conv : Var g d → g.X ⊕ g.Y :=
      Sum.elim (fun k => .inr k.1) (fun e => .inl e.1) with hconv
    have hls : J.map (fun k => (.inr k.1 : g.X ⊕ g.Y)) ++ C'.map (fun e => .inl e.1) =
        (J.map Sum.inl ++ C'.map Sum.inr).map conv := by
      rw [List.map_append, List.map_map, List.map_map]
      rfl
    have hmem (a : Fin j) : conv (I a) ∈
        J.map (fun k => (.inr k.1 : g.X ⊕ g.Y)) ++ C'.map (fun e => .inl e.1) := by
      rw [hls]
      exact List.mem_map_of_mem (hperm.mem_iff.1 (List.mem_ofFn.2 ⟨a, rfl⟩))
    have hbl (s : Var g d) : blockLabel g (conv s) = lab s := by
      rcases s with s | s <;> rfl
    have hb' := hb _ (hmem a₁) _ (hmem a₂)
    have hz (x : g.X) : euclidSite (0 : EuclidCoords g.X d) x = 0 := rfl
    have hcut {m : ℕ} (I' : Fin m → g.X ⊕ g.Y) :
        cutLoss D.tests.τ (0 : EuclidCoords g.X d) I' = 1 := by
      unfold cutLoss
      refine ite_eq_right fun ⟨x, _, hx⟩ => ?_
      rw [hz, norm_zero] at hx
      linarith
    have hweight (Y : g.Y) : siteWeight rate (0 : EuclidCoords g.X d) Y = 1 := by
      simp [siteWeight, hz]
    rw [hcut, hweight, hbl, hbl] at hb'
    have hjet := iteratedFDeriv_eq_euclidJet (F := core D) (p := 0) hsm I
    rw [coeffs, abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos j)).trans ?_
    rw [hjet, ← hJ, ← hC']
    simpa only [mul_one, Prod.fst_zero, Prod.snd_zero] using hb'
  refine ⟨tensorPoly 4 (coeffs D 4) - rename Sum.inr (areaTwo g d),
    tensorPoly 6 (coeffs D 6) - rename Sum.inr (areaFour g d), ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le (totalDegree_tensorPoly_le _ _) ?_)
    exact (totalDegree_rename_le _ _).trans (degree_areaTwo.trans (by norm_num))
  · refine (totalDegree_sub _ _).trans (max_le (totalDegree_tensorPoly_le _ _) ?_)
    exact (totalDegree_rename_le _ _).trans (degree_areaFour.trans (by norm_num))
  · intro θ y
    have hy : Sum.elim θ y ∘ (Sum.inr : EuclidCoord g.X d → Var g d) = y := rfl
    simp only [ConditionalData.actionTerms, map_sub, eval_rename, hy, eval_areaTwo,
      eval_areaFour, ← coreTerm_eq_eval D _ hsm]
  · intro J C' hJC
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    constructor
    · refine (csum_term_le lab siteDist (by norm_num) _ hC₀.le hrate.le hS1 zero_le_one hsum
        (hT 4 (by norm_num) (by norm_num)) _ csum_pderiv_areaTwo J C' hJC).trans ?_
      linarith
    · refine (csum_term_le lab siteDist le_rfl _ hC₀.le hrate.le hS1 hd0 hsum
        (hT 6 (by norm_num) (by norm_num)) _ csum_pderiv_areaFour J C' hJC).trans ?_
      linarith

end SigmaModel.PolePolynomials
