module

public import SigmaModel.Defs.Spin.Action
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Lift.FlatCost.PolyGraph
import SigmaModel.Proofs.Lift.FlatCost.LocalSlice
import SigmaModel.Proofs.Lift.FlatScore.PolynomialSupport

/-!
# Local polynomial terms for `SpinAuxPotentialBound.Stmt`
L3267 and L3326. Factoring the squared chart scale from each relative
projection preserves the compensations in the degree-two summand.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinAuxPotential

open LiftFlat LiftFlatScore

theorem pair_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p : E} {t A : ℝ} (o v w : E → Amb n), |t| ≤ 1 / 4096 → 1 ≤ A →
      ‖o p‖ ≤ 1 → ‖v p‖ ≤ 1 → ‖w p‖ ≤ 1 →
      JetAt 4 o p A → JetAt 4 v p A → JetAt 4 w p A →
      JetAt 4 (fun q => pairScaled t (o q) (v q) (w q)) p (24 * C * A ^ 4) := by
  let S := Metric.closedBall (0 : ℝ) (1 / 4096) ×ˢ
    (Metric.closedBall (0 : Amb n) 1 ×ˢ
      (Metric.closedBall (0 : Amb n) 1 ×ˢ Metric.closedBall (0 : Amb n) 1))
  let F := fun p : ℝ × Amb n × Amb n × Amb n =>
    pairScaled p.1 p.2.1 p.2.2.1 p.2.2.2
  have hs : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hd (p : ℝ × Amb n × Amb n × Amb n) (h : p ∈ S) : ContDiffAt ℝ 4 F p := by
    have ht : |p.1| ≤ 1 / 4096 := by simpa using h.1
    have h₁ : ‖p.2.1‖ ≤ 1 := by simpa using h.2.1
    have h₂ : ‖p.2.2.1‖ ≤ 1 := by simpa using h.2.2.1
    have h₃ : ‖p.2.2.2‖ ≤ 1 := by simpa using h.2.2.2
    exact contDiffAt_pairScaled contDiffAt_fst (by fun_prop) (by fun_prop) (by fun_prop)
      (radicand_pos ht (h₁.trans (by norm_num))) (radicand_pos ht (h₂.trans (by norm_num)))
      (radicand_pos ht (h₃.trans (by norm_num)))
  obtain ⟨C, hC, h⟩ := JetAt.compact hs hd
  refine ⟨C, hC, ?_⟩
  intro E _ _ p t A o v w ht hA ho hv hw h₁ h₂ h₃
  have hm : (t, o p, v p, w p) ∈ S := ⟨by simpa using ht, by simpa using ho,
    by simpa using hv, by simpa using hw⟩
  have hc : ‖t‖ ≤ A := ht.trans (by linarith)
  have hj := ((JetAt.const 4 t p).mono hc).pair (h₁.pair (h₂.pair h₃))
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  simpa only [Function.comp_def, F, max_self, max_eq_right hA, hfac] using hj.comp (h _ hm)

private theorem product_jet {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset I) (f : I → E → ℝ) (p : E) {A : ℝ}
    (h : ∀ i ∈ s, JetAt 4 (f i) p A) :
    JetAt 4 (fun q => ∏ i ∈ s, f i q) p ((16 * A) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JetAt.const 4 (1 : ℝ) p
  | insert i s hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hi, pow_succ']
    simpa only [Finset.prod_insert hi, show (2 : ℝ) ^ 4 = 16 by norm_num] using h₁.mul h₂

/-- Each relative projection pair provides a squared-scale factor. The bound
includes the coefficient of the compensated degree-two term. -/
theorem poly_term_jet (n : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : E) (e : Sph n) (τ : ℝ) (_ht : τ ^ 2 ≤ 1 / 4096)
      (u : E → Site 0 0 → Amb n) (q : E → Config (Site 0 0) n),
      (∀ x i, ‖u x i‖ ≤ 1) → (∀ x i, inner ℝ (e : Amb n) (u x i) = 0) →
      (∀ x i, (q x i : Amb n) = graphHeight (τ ^ 2) (u x i) • (e : Amb n) + τ • u x i) →
      (∀ i, JetAt 4 (fun x => u x i) p A) →
      ∀ {h : ℕ}, h ≤ 3 → ∀ (sym : Finset (Bool × Bool × Bool))
        (d : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0),
      JetAt 4 (fun x => polyTermOn sym d o (q x)) p
        ((τ ^ 2) ^ h * C *
          (1 + if h = 1 then ∑ i, |dispInner (d i).1 (d i).2| else 0)) := by
  obtain ⟨B, hB, hp⟩ := pair_jet n
  let P := 24 * B * A ^ 4
  let C := 8 * (16 * P) ^ 3 + P
  have hP : 1 ≤ P := by
    have htP : 1 ≤ A ^ 4 := one_le_pow₀ hA
    dsimp [P]
    nlinarith
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity : 0 ≤ 8 * (16 * P) ^ 3) |>.trans' hP
  refine ⟨C, hC, ?_⟩
  intro E _ _ p e τ ht u q hu hv hq hU h hh sym d o
  let t := τ ^ 2
  have ht₀ : 0 ≤ t := sq_nonneg τ
  have ht' : |t| ≤ 1 / 4096 := by rwa [abs_of_nonneg ht₀]
  have hr (x i) : 0 ≤ 1 - t * ‖u x i‖ ^ 2 :=
    (radicand_pos ht' ((hu x i).trans (by norm_num))).le
  have hpair (x y : Site 0 0) :
      JetAt 4 (fun s => inner ℝ (tangAt (q s) o x) (tangAt (q s) o y)) p (t * P) := by
    have h := hp (fun s => u s o) (fun s => u s x) (fun s => u s y)
      ht' hA (hu p o) (hu p x) (hu p y) (hU o) (hU x) (hU y)
    have he : (fun s => inner ℝ (tangAt (q s) o x) (tangAt (q s) o y)) =
        fun s => t • pairScaled t (u s o) (u s x) (u s y) := by
      funext s
      exact read_projected_pair e _ _ _ τ _ _ _ (hv s o) (hv s x) (hv s y)
        (hr s o) (hr s x) (hr s y) (hq s o) (hq s x) (hq s y)
    rw [he]
    simpa only [Real.norm_of_nonneg ht₀] using h.smul t
  have hsym : (sym.card : ℝ) ≤ 8 := by
    exact_mod_cast (sym.card_le_univ.trans (by decide : Fintype.card (Bool × Bool × Bool) ≤ 8))
  have hinv : ‖((sym.card : ℝ)⁻¹)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rcases Nat.eq_zero_or_pos sym.card with hz | hz
    · simp [hz]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hz)
  have hsymJets := JetAt.sum (B := fun _ => (16 * (t * P)) ^ h) sym fun s _ => by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      product_jet Finset.univ (fun (i : Fin h) x =>
        inner ℝ (tangAt (q x) o (o + sqMap s (d i).1))
          (tangAt (q x) o (o + sqMap s (d i).2))) p (fun i _ => hpair _ _)
  have hfirst : JetAt 4 (fun x =>
      (∑ s ∈ sym, ∏ i, inner ℝ (tangAt (q x) o (o + sqMap s (d i).1))
        (tangAt (q x) o (o + sqMap s (d i).2))) / sym.card) p (t ^ h * C) := by
    have H := hsymJets.smul ((sym.card : ℝ)⁻¹)
    simp only [Finset.sum_const, nsmul_eq_mul] at H
    simp only [div_eq_inv_mul, ← smul_eq_mul]
    refine H.mono ?_
    have hZ : 1 ≤ 16 * P := by linarith
    calc
      _ ≤ 8 * (16 * (t * P)) ^ h := (mul_le_of_le_one_left (by positivity) hinv).trans
        (mul_le_mul_of_nonneg_right hsym (by positivity))
      _ = t ^ h * (8 * (16 * P) ^ h) := by
        rw [show 16 * (t * P) = t * (16 * P) by ring, mul_pow]
        ring
      _ ≤ t ^ h * C := by
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ hh) (by norm_num)).trans
            (le_add_of_nonneg_right (zero_le_one.trans hP))) (by positivity)
  have hunit : JetAt 4 (fun x => unitSquare (q x) o) p (t * P) := by
    have hk (i : Fin 2) := (hpair (o + step 0 0 i) (o + step 0 0 i)).add
      (hpair (o - step 0 0 i) (o - step 0 0 i))
    have hd := (JetAt.sum Finset.univ (fun i _ => hk i)).smul (1 / 4 : ℝ)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hd
    convert hd using 1
    · funext x
      simp only [unitSquare, real_inner_self_eq_norm_sq, smul_eq_mul]
      ring
    · norm_num
      ring
  unfold polyTermOn
  split_ifs with h₁
  · subst h
    have hJ := hfirst.sub (hunit.smul (∑ i, dispInner (d i).1 (d i).2))
    refine hJ.mono ?_
    have hd : |∑ i, dispInner (d i).1 (d i).2| ≤ ∑ i, |dispInner (d i).1 (d i).2| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le Finset.univ (fun i => dispInner (d i).1 (d i).2)
    have hpC : P ≤ C := le_add_of_nonneg_left (by positivity)
    simp only [pow_one, Real.norm_eq_abs]
    calc
      _ ≤ t * C + (∑ i, |dispInner (d i).1 (d i).2|) * (t * C) := by gcongr
      _ = _ := by ring
  · simpa only [sub_zero, add_zero, mul_one] using hfirst

private theorem coefficient_scale {b S τ : ℝ} (hb : 1 ≤ b) (hS : 1 ≤ S)
    (hτ : b * τ ^ 2 = S ^ 2) {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    b ^ ((p.2 : ℤ) - p.1) * (τ ^ 2) ^ p.2 ≤ b⁻¹ * S ^ 6 := by
  have hb₀ := zero_lt_one.trans_le hb
  have hord : 1 ≤ p.1 ∧ p.2 ≤ 3 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [zpow_sub₀ hb₀.ne', zpow_natCast, zpow_natCast, div_mul_eq_mul_div, ← mul_pow, hτ,
    div_eq_mul_inv, ← inv_pow]
  have hpow : (S ^ 2) ^ p.2 ≤ S ^ 6 :=
    (pow_le_pow_right₀ (one_le_pow₀ hS) hord.2).trans_eq (by ring)
  have hInv : b⁻¹ ^ p.1 ≤ b⁻¹ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr hb₀.le)
      (inv_le_one_of_one_le₀ hb) hord.1
  exact (mul_le_mul hpow hInv (by positivity) (by positivity)).trans_eq (mul_comm _ _)

/-- The polynomial part at one anchor in the plane. -/
@[expose] noncomputable def localPolynomial {n : ℕ} (coef : PolyCoef)
    (sym : Finset (Bool × Bool × Bool))
    (σ b : ℝ) (o : Site 0 0) (q : Config (Site 0 0) n) : ℝ :=
  ∑ j ∈ polyOrders, b ^ ((j.2 : ℤ) - j.1) *
    ∑' d : Fin j.2 → Site 0 0 × Site 0 0,
      if (∑ i, (euclNorm (toLattice (d i).1) + euclNorm (toLattice (d i).2))) ≤ σ ^ 5 then
        coef j.1 j.2 d * polyTermOn sym d o q
      else 0

/-- After summing the retained coefficients, the five polynomial orders are
bounded by squared noise times the sixth power of the clipping scale. -/
theorem localPolynomial_jet (n : ℕ) (A : ℝ) (hA : 1 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : E) (e : Sph n) (b τ S σ B : ℝ), 1 ≤ b → 1 ≤ S → 0 ≤ B →
      τ ^ 2 ≤ 1 / 4096 → b * τ ^ 2 = S ^ 2 →
      (u : E → Site 0 0 → Amb n) → (q : E → Config (Site 0 0) n) →
      (∀ x i, ‖u x i‖ ≤ 1) → (∀ x i, inner ℝ (e : Amb n) (u x i) = 0) →
      (∀ x i, (q x i : Amb n) = graphHeight (τ ^ 2) (u x i) • (e : Amb n) + τ • u x i) →
      (∀ i, JetAt 4 (fun x => u x i) p A) →
      ∀ (coef : PolyCoef) (rates : ℕ → ℕ → ℝ), CoefBound coef rates B →
      ∀ (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0),
      JetAt 4 (fun x => localPolynomial coef sym σ b o (q x)) p (C * B * b⁻¹ * S ^ 6) := by
  obtain ⟨D, hD, htj⟩ := poly_term_jet n A hA
  refine ⟨5 * D, by linarith, ?_⟩
  intro E _ _ p e b τ S σ B hb hS hB ht hs u q hu hv hq hU coef rates hcoef sym o
  let terms (j : ℕ × ℕ) := retained j.2 (σ ^ 5)
  let weight (j : ℕ × ℕ) (d : Fin j.2 → Site 0 0 × Site 0 0) :=
    1 + if j.2 = 1 then ∑ i, |dispInner (d i).1 (d i).2| else 0
  have hterm (j : ℕ × ℕ) (hj : j ∈ polyOrders) :
      JetAt 4 (fun x => b ^ ((j.2 : ℤ) - j.1) *
        ∑ d ∈ terms j, coef j.1 j.2 d * polyTermOn sym d o (q x)) p (D * B * b⁻¹ * S ^ 6) := by
    have hj₃ : j.2 ≤ 3 := by
      simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    have hd (d : Fin j.2 → Site 0 0 × Site 0 0) := htj p e τ ht u q hu hv hq hU hj₃ sym d o
    have hsum := (JetAt.sum (terms j) fun d _ => (hd d).smul (coef j.1 j.2 d)).smul
      (b ^ ((j.2 : ℤ) - j.1))
    refine hsum.mono ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg (zero_le_one.trans hb) _)]
    have hweight (d : Fin j.2 → Site 0 0 × Site 0 0) : 0 ≤ weight j d := by
      dsimp [weight]
      split <;> positivity
    have hn : (∑ d ∈ terms j, |coef j.1 j.2 d| * weight j d) ≤ B :=
      poly_coef_sum_le hcoef hj (terms j)
    have he :
        (∑ d ∈ terms j, |coef j.1 j.2 d| * ((τ ^ 2) ^ j.2 * D * weight j d)) =
          (τ ^ 2) ^ j.2 * D * ∑ d ∈ terms j, |coef j.1 j.2 d| * weight j d := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change b ^ ((j.2 : ℤ) - j.1) *
      (∑ d ∈ terms j, |coef j.1 j.2 d| * ((τ ^ 2) ^ j.2 * D * weight j d)) ≤ _
    rw [he, ← mul_assoc, ← mul_assoc]
    have hnonneg : 0 ≤ ∑ d ∈ terms j, |coef j.1 j.2 d| * weight j d :=
      Finset.sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (hweight d)
    calc
      _ ≤ (b⁻¹ * S ^ 6 * D) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_right (coefficient_scale hb hS hs hj)
          (zero_le_one.trans hD)) hn hnonneg (by positivity)
      _ = _ := by ring
  have he (j : ℕ × ℕ) (x : E) :
      (∑' d : Fin j.2 → Site 0 0 × Site 0 0,
        if (∑ i, (euclNorm (toLattice (d i).1) + euclNorm (toLattice (d i).2))) ≤ σ ^ 5
        then coef j.1 j.2 d * polyTermOn sym d o (q x) else 0) =
        ∑ d ∈ terms j, coef j.1 j.2 d * polyTermOn sym d o (q x) := by
    classical
    rw [tsum_eq_sum (s := terms j)]
    · exact Finset.sum_congr rfl fun d hd => ite_eq_left (mem_retained.mp hd)
    · intro d hd
      exact ite_eq_right (fun hm => hd (mem_retained.mpr hm))
  simpa only [localPolynomial, he, Finset.sum_const, nsmul_eq_mul,
    show polyOrders.card = 5 by decide,
    Nat.cast_ofNat, mul_assoc] using JetAt.sum polyOrders hterm

/-- The folded, truncated polynomial sector is the sum of the local bounds. -/
theorem poly_fold_jet (n : ℕ) (A : ℝ) (hA : 1 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup X] [Fintype X]
      (T : Periods X) (p : E) (e : Sph n) (b τ S σ B : ℝ), 1 ≤ b → 1 ≤ S → 0 ≤ B →
      τ ^ 2 ≤ 1 / 4096 → b * τ ^ 2 = S ^ 2 →
      (u : E → X → Amb n) → (q : E → Config X n) →
      (∀ x i, ‖u x i‖ ≤ 1) → (∀ x i, inner ℝ (e : Amb n) (u x i) = 0) →
      (∀ x i, (q x i : Amb n) = graphHeight (τ ^ 2) (u x i) • (e : Amb n) + τ • u x i) →
      (∀ i, JetAt 4 (fun x => u x i) p A) →
      ∀ (coef : PolyCoef) (rates : ℕ → ℕ → ℝ), CoefBound coef rates B →
      ∀ (sym : Finset (Bool × Bool × Bool)),
      JetAt 4 (fun x => ∑ o, localPolynomial coef sym σ b (toPlane (T.lift o))
        (fun y => q x (T.proj (toLattice y)))) p
        ((Fintype.card X : ℝ) * C * B * b⁻¹ * S ^ 6) := by
  obtain ⟨C, hC, h⟩ := localPolynomial_jet n A hA
  refine ⟨C, hC, ?_⟩
  intro E X _ _ _ _ T p e b τ S σ B hb hS hB ht hs u q hu hv hq hU coef rates hcoef sym
  let s := fun y : Site 0 0 => T.proj (toLattice y)
  have hj (o : X) := h p e b τ S σ B hb hS hB ht hs (fun x y => u x (s y))
    (fun x y => q x (s y)) (fun x y => hu x _) (fun x y => hv x _) (fun x y => hq x _)
    (fun y => hU _) coef rates hcoef sym (toPlane (T.lift o))
  simpa only [s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using
    JetAt.sum Finset.univ (fun o _ => hj o)

end SigmaModel.SpinAuxPotential
