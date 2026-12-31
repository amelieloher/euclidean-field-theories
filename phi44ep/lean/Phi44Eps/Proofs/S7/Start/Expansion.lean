module

public import Phi44Eps.Proofs.S7.Start.Leading
public import Phi44Eps.Proofs.S7.Start.Size
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.OneSpin.Cumulants
import Phi44Eps.Proofs.S7.Start.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# The leading terms of the fourth and the sixth cumulant

Paper `paper/phi44eps.tex`, lines 1967–1986 (Step 4 of the proof of Lemma 7.5): `V₂ - T₂ = O(g²)` and `V₃ - T₃ = O(g³)` in the weighted norm, for all `t` and in every finite set. The differences have this size at `t = 0`
(e.flow.onespin), and they satisfy linear equations with errors of this size.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedLength

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- `T₂ = 6g ∑_w ∏_i G(x_i,w)` (line 1971). -/
noncomputable def quarticLead (g : ℝ) (μ : Measure (X → ℝ)) (x : ι → X) : ℝ := 6 * g * star (pairMoment μ) x

/-- `T₃` (line 1972), with the sum over all sets of three elements. -/
noncomputable def sexticLead (g : ℝ) (μ : Measure (X → ℝ)) (x : ι → X) : ℝ := 18 * g ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset ι), pairTree (pairMoment μ) B x

/-! ### The trees without bonds -/

omit [DecidableEq ι] in
private theorem star_diagonal_const (v : ℝ) (z : X) : star (fun x y : X => if x = y then v else 0) (fun _ : ι => z) = v ^ Fintype.card ι ∨ IsEmpty ι := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact .inr h
  refine .inl ?_
  rw [star, sum_eq_single z]
  · simp [prodG]
  · intro w _ hw
    exact prod_eq_zero (mem_univ (Classical.arbitrary ι)) (by simp [Ne.symm hw])
  · simp

omit [DecidableEq ι] in
private theorem star_diagonal_zero (v : ℝ) (x : ι → X) {i j : ι} (hij : x i ≠ x j) : star (fun x y : X => if x = y then v else 0) x = 0 := by
  refine sum_eq_zero fun w _ => ?_
  by_cases h : x i = w
  · exact prod_eq_zero (mem_univ j) (ite_eq_right fun h' => hij (h.trans h'.symm))
  · exact prod_eq_zero (mem_univ i) (ite_eq_right h)

private theorem pairTree_diagonal (v : ℝ) (B : Finset ι) (x : ι → X) :
    pairTree (fun x y : X => if x = y then v else 0) B x = v * star (fun x y : X => if x = y then v else 0) x := by
  rw [star, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a]
  · have h : twoPoints B a a = fun _ : ι => a := by funext i; simp [twoPoints]
    rw [h]
    exact congrArg (· * _) (ite_eq_left rfl)
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-! ### Two lemmas -/

omit [Fintype ι] [DecidableEq ι] in
private theorem kerBound_of_pin {d : X → X → ℝ} {c : ℝ} (hc : 0 ≤ c) {M : X → X → ℝ} {C : ℝ} (h : PinBound d c (fun x : Fin 2 → X => M (x 0) (x 1)) C) : KerBound d c M C := by
  have key (i : Fin 2) (o : X) : ∑ p : X × X, (if (![p.1, p.2] : Fin 2 → X) i = o then |M p.1 p.2| * Real.exp (c * d p.1 p.2) else 0) ≤ C := by
    refine le_trans ?_ (h i o)
    rw [← (finTwoArrowEquiv X).symm.sum_comp]
    refine sum_le_sum fun p _ => ?_
    change (if (![p.1, p.2] : Fin 2 → X) i = o then _ else _) ≤ (if (![p.1, p.2] : Fin 2 → X) i = o then _ else _)
    split_ifs
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_diam d (![p.1, p.2] : Fin 2 → X) 0 1) hc)) (abs_nonneg _)
    · exact le_rfl
  constructor <;> intro o
  · have h1 := key 0 o
    simp only [Matrix.cons_val_zero, Fintype.sum_prod_type] at h1
    rw [sum_eq_single o (fun b _ hb => by simp [hb]) (by simp)] at h1
    simpa using h1
  · have h1 := key 1 o
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fintype.sum_prod_type] at h1
    rw [sum_comm, sum_eq_single o (fun b _ hb => by simp [hb]) (by simp)] at h1
    simpa using h1

private theorem gronwall_abs {d : X → X → ℝ} {c K N D : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hD : 0 ≤ D) {F F' : ℝ → (ι → X) → ℝ}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun s => F s x) (F' t x) t)
    (hGF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ C, 0 ≤ C → PinBound d c (F t) C → PinBound d c (F' t) (K * C + D)) (h0 : PinBound d c (F 0) N) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, PinBound d c (F t) (Real.exp (K + 1) * (N + D)) :=
  gronwall hK hN hD (G := fun t x => |F' t x|) hF (fun _ _ _ => ⟨fun _ => le_abs_self _, fun _ => neg_le_abs _⟩)
    (fun t ht C hC h => (hGF t ht C hC h).mono (fun _ => (abs_abs _).le) le_rfl) h0

section Setup

variable {a A K C₁ : ℝ} {d J : X → X → ℝ} {c m g : ℝ}

/-- The two-point function without bonds. -/
private theorem pairMoment_start (hg : 0 < g) : pairMoment (bondLaw g J m 0) =
    fun x y : X => if x = y then signedCumulant (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -m) 0) (fun _ : Fin (2 * 1) => ()) else 0 := by
  have hg' := ENNReal.ofReal_pos.2 hg
  funext x y
  rw [← cumulant_pair hg, bondLaw_zero]
  split_ifs with h
  · subst h
    have e : (![x, x] : Fin 2 → X) = fun _ => x := by funext i; fin_cases i <;> rfl
    rw [e]
    exact free_cumulant_const hg' _ x
  · exact free_cumulant_eq_zero hg' (-m) ![x, y] (i := 0) (j := 1) h

private theorem cumulant_const (hg : 0 < g) {n : ℕ} (hι : Fintype.card ι = 2 * n) (z : X) : signedCumulant (bondLaw g J m 0) (fun _ : ι => z) =
    signedCumulant (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -m) 0) (fun _ : Fin (2 * n) => ()) := by
  rw [bondLaw_zero, free_cumulant_const (ENNReal.ofReal_pos.2 hg)]
  exact FlowEquations.signedCumulant_comp_equiv (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -m) 0) (Fintype.equivFinOfCardEq hι) (fun _ : Fin (2 * n) => ())

private theorem loop_bound (h : Bonds a A K C₁ d c J m g) (hK : 0 ≤ K) {t C : ℝ}
    (hV : PinBound d c (fun x : Option (Option (Fin 2)) → X => signedCumulant (bondLaw g J m t) x) (C * g)) :
    KerBound d c (loopKernel (bondLaw g J m t) J) (1 / 2 * (K * C) * g) := by
  refine kerBound_of_pin h.rate ?_
  have h1 := (hV.contactSum h.dist h.rate (h.bond.abs_le h.dist h.rate) hK).const_mul (1 / 2)
  refine h1.mono (fun x => le_of_eq (congrArg _ ?_)) (le_of_eq ?_)
  · rw [loopKernel]
    congr 2
    funext i
    fin_cases i <;> rfl
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring

end Setup

/-- **The fourth cumulant** (lines 1979–1986): `V₂ - T₂ = O(g²)`. -/
theorem exists_quartic (a A K C₁ : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (d J : X → X → ℝ) (c m g : ℝ), Bonds a A K C₁ d c J m g → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = 4 →
        PinBound d c (fun x : ι → X => signedCumulant (bondLaw g J m t) x - quarticLead g (bondLaw g J m t) x) (C * g ^ 2) := by
  obtain ⟨Cs, hCs, hs⟩ := exists_size a A K C₁ ha hK hC₁ 3 (by norm_num)
  obtain ⟨Cv, hCv⟩ := oneSpinCumulants a A ha 2 (by norm_num)
  set L : ℝ := 4 * (C₁ * K) with hL
  set R : ℝ := 1 / 2 * (K * Cs) with hR
  set D : ℝ := 1 / 2 * (K * Cs) + 6 * (4 * (R * C₁ ^ 3)) with hD
  have hL0 : 0 ≤ L := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hD0 : 0 ≤ D := by positivity
  refine ⟨Real.exp (L + 1) * (|Cv| + D), by positivity, fun X _ _ d J c m g h t ht ι _ _ hι => ?_⟩
  have hg := h.coupling.1
  have h3 := gronwall_abs (d := d) (c := c) (K := L) (N := |Cv| * g ^ 2) (D := D * g ^ 2)
    (F := fun t (x : ι → X) => signedCumulant (bondLaw g J m t) x - quarticLead g (bondLaw g J m t) x)
    hL0 (by positivity) (by positivity) (fun t _ x => (hasDerivAt_cumulant hg h.bond_symm (n := 2) le_rfl hι x t).sub
      ((hasDerivAt_star (fun x y => hasDerivAt_pair hg h.bond_symm x y t) x).const_mul (6 * g))) (fun t ht B hB hF => ?_) ?_ t ht
  · refine h3.mono (fun _ => le_rfl) (le_of_eq ?_)
    ring
  · have hr := loop_bound h hK (by simpa using hs 2 (by norm_num) (by norm_num) X d J c m g h t ht (Option (Option (Fin 2))) (by simp))
    have h4 := hF.edgeOp h.dist h.rate (h.leg hK hC₁ ht) (by positivity) hB
    have h5 := ((hs 3 (by norm_num) le_rfl X d J c m g h t ht (Option (Option ι)) (by simp [hι])).contactSum h.dist h.rate (h.bond.abs_le h.dist h.rate) hK).const_mul
      (-(1 / 2))
    have h6 := (starDefect_bound (ι := ι) h.dist h.rate (h.pair t ht) hC₁ hr (by positivity)).const_mul (6 * g)
    refine ((h4.add h5).add h6).mono (fun x => le_of_eq (congrArg _ ?_)) (le_of_eq ?_)
    · have h7 : middleSum (bondLaw g J m t) J x = 0 := by
        rw [middleSum, sum_eq_zero, mul_zero]
        intro B hB
        have h8 := (mem_filter.1 hB).2
        omega
      rw [h7, edgeOp_sub]
      have h8 : edgeOp (leg (bondLaw g J m t) J) (quarticLead g (bondLaw g J m t)) x =
          6 * g * edgeOp (leg (bondLaw g J m t) J) (star (pairMoment (bondLaw g J m t))) x := edgeOp_mul _ _ _ _
      rw [h8]
      ring
    · have h9 : |6 * g| = 6 * g := abs_of_pos (by positivity)
      have h10 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      rw [h9, h10, hι, hD, hL, hR]
      norm_num
      ring
  · refine h.start (fun x i j hij => ?_) fun z => ?_
    · rw [quarticLead, pairMoment_start hg, star_diagonal_zero _ x hij, bondLaw_zero, free_cumulant_eq_zero (ENNReal.ofReal_pos.2 hg) _ x hij]
      ring
    · have h4 := (hCv m h.mass g h.coupling).2.2.1
      have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
      have h5 := (star_diagonal_const (ι := ι) (signedCumulant (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -m) 0) (fun _ : Fin (2 * 1) => ())) z).resolve_right
        (not_isEmpty_of_nonempty ι)
      rw [cumulant_const hg (n := 2) hι, quarticLead, pairMoment_start hg, h5, hι]
      exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self Cv) (by positivity))

omit [DecidableEq ι] in
private theorem middle_sets (hι : Fintype.card ι = 6) :
    (univ.filter fun B : Finset ι => Odd #B ∧ 3 ≤ #B ∧ #B + 3 ≤ Fintype.card ι) = powersetCard 3 (univ : Finset ι) := by
  ext B
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  constructor
  · rintro ⟨-, h1, h2⟩
    omega
  · intro h
    exact ⟨h ▸ by decide, by omega, by omega⟩

omit [DecidableEq X] [Fintype ι] [DecidableEq ι] in
private theorem join_mul (J : X → X → ℝ) (B C : Finset ι) (s : ℝ) (F : (Option B → X) → ℝ) (F' : (Option C → X) → ℝ) (x : ι → X) :
    joinSum J B C (fun z => s * F z) (fun z => s * F' z) x = s ^ 2 * joinSum J B C F F' x := by
  simp only [joinSum, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [DecidableEq X] [Fintype ι] [DecidableEq ι] in
private theorem join_diff (J : X → X → ℝ) (B C : Finset ι) (F T : (Option B → X) → ℝ) (F' T' : (Option C → X) → ℝ) (x : ι → X) :
    joinSum J B C F F' x - joinSum J B C T T' x = joinSum J B C (fun z => F z - T z) F' x + joinSum J B C T (fun z => F' z - T' z) x := by
  simp only [joinSum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- **The sixth cumulant** (lines 1979–1986): `V₃ - T₃ = O(g³)`. -/
theorem exists_sextic (a A K C₁ : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (d J : X → X → ℝ) (c m g : ℝ), Bonds a A K C₁ d c J m g → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = 6 →
        PinBound d c (fun x : ι → X => signedCumulant (bondLaw g J m t) x - sexticLead g (bondLaw g J m t) x) (C * g ^ 3) := by
  obtain ⟨Cs, hCs, hs⟩ := exists_size a A K C₁ ha hK hC₁ 4 (by norm_num)
  obtain ⟨C₂, hC₂, hq⟩ := exists_quartic a A K C₁ ha hK hC₁
  obtain ⟨Cv, hCv⟩ := oneSpinCumulants a A ha 3 (by norm_num)
  set L : ℝ := 6 * (C₁ * K) with hL
  set R : ℝ := 1 / 2 * (K * Cs) with hR
  set D : ℝ := 1 / 2 * (20 * (K * C₂ * Cs + K * (6 * C₁ ^ 4) * C₂)) + 1 / 2 * (K * Cs) + 18 * (20 * (R * C₁ ^ 6 + 6 * (C₁ * (R * C₁ ^ 5)))) with hD
  have hL0 : 0 ≤ L := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hD0 : 0 ≤ D := by positivity
  refine ⟨Real.exp (L + 1) * (|Cv| + D), by positivity, fun X _ _ d J c m g h t ht ι _ _ hι => ?_⟩
  have hg := h.coupling.1
  have hcard : #(powersetCard 3 (univ : Finset ι)) = 20 := by rw [card_powersetCard, card_univ, hι]; rfl
  have h3 := gronwall_abs (d := d) (c := c) (K := L) (N := |Cv| * g ^ 3) (D := D * g ^ 3)
    (F := fun t (x : ι → X) => signedCumulant (bondLaw g J m t) x - sexticLead g (bondLaw g J m t) x)
    hL0 (by positivity) (by positivity) (fun t _ x => (hasDerivAt_cumulant hg h.bond_symm (n := 3) (by norm_num) hι x t).sub
      ((HasDerivAt.fun_sum fun B _ => hasDerivAt_pairTree (fun x y => hasDerivAt_pair hg h.bond_symm x y t) B x).const_mul (18 * g ^ 2)))
    (fun t ht B hB hF => ?_) ?_ t ht
  · refine h3.mono (fun _ => le_rfl) (le_of_eq ?_)
    ring
  · set μ := bondLaw g J m t with hμ
    have hG := h.pair t ht
    have hr := loop_bound h hK (by simpa using hs 2 (by norm_num) (by norm_num) X d J c m g h t ht (Option (Option (Fin 2))) (by simp))
    have h4 := hF.edgeOp h.dist h.rate (h.leg hK hC₁ ht) (by positivity) hB
    have h5 := ((hs 4 (by norm_num) le_rfl X d J c m g h t ht (Option (Option ι)) (by simp [hι])).contactSum h.dist h.rate (h.bond.abs_le h.dist h.rate) hK).const_mul
      (-(1 / 2))
    have h6 := (PinBound.sum (powersetCard 3 (univ : Finset ι)) fun B _ => pairDefect_bound h.dist h.rate hG hC₁ hr (by positivity) B).const_mul (18 * g ^ 2)
    have h7 := (PinBound.sum (powersetCard 3 (univ : Finset ι))
      (F := fun B x => joinSum J B Bᶜ (fun z => signedCumulant μ z - quarticLead g μ z) (fun z => signedCumulant μ z) x +
        joinSum J B Bᶜ (quarticLead g μ) (fun z => signedCumulant μ z - quarticLead g μ z) x)
      (C := fun _ => K * (C₂ * g ^ 2) * (Cs * g) + K * (6 * g * C₁ ^ 4) * (C₂ * g ^ 2)) fun B hB => by
        have h8 := (mem_powersetCard.1 hB).2
        have h9 := card_add_card_compl B
        have e1 : Fintype.card (Option B) = 4 := by rw [Fintype.card_option, Fintype.card_coe, h8]
        have e2 : Fintype.card (Option (Bᶜ : Finset ι)) = 4 := by rw [Fintype.card_option, Fintype.card_coe]; omega
        have hBB : ∀ i, i ∈ B ∨ i ∈ Bᶜ := fun i => by simp [em]
        have hV := hs 2 (by norm_num) (by norm_num) X d J c m g h t ht (Option (Bᶜ : Finset ι)) e2
        have hT := (star_bound (ι := Option B) h.dist h.rate hG hC₁).const_mul (6 * g)
        rw [e1, abs_of_pos (by positivity : 0 < 6 * g)] at hT
        rw [show 2 - 1 = 1 from rfl, pow_one] at hV
        exact ((hq X d J c m g h t ht _ e1).joinSum h.dist h.rate h.bond hBB hV hK (by positivity) (by positivity)).add
          (PinBound.joinSum h.dist h.rate h.bond hBB hT (hq X d J c m g h t ht _ e2) hK (by positivity) (by positivity))).const_mul (1 / 2)
    refine (((h4.add h7).add h5).add h6).mono (fun x => le_of_eq (congrArg _ ?_)) (le_of_eq ?_)
    · have h8 : edgeOp (leg μ J) (sexticLead g μ) x = 18 * g ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset ι), edgeOp (leg μ J) (pairTree (pairMoment μ) B) x := by
        have h9 := edgeOp_mul (leg μ J) (18 * g ^ 2) (fun y : ι → X => ∑ B ∈ powersetCard 3 (univ : Finset ι), pairTree (pairMoment μ) B y) x
        rw [edgeOp_sum] at h9
        exact h9
      have h10 (B : Finset ι) : ∑ a, ∑ b, (∑ z, leg μ J a z * pairMoment μ z b) * prodG (pairMoment μ) (twoPoints B a b) x =
          joinSum J B Bᶜ (star (pairMoment μ)) (star (pairMoment μ)) x := sum_join_star _ J (pairMoment_comm μ) B x
      have h11 (B : Finset ι) : joinSum J B Bᶜ (fun z => signedCumulant μ z) (fun z => signedCumulant μ z) x =
          (joinSum J B Bᶜ (fun z => signedCumulant μ z - quarticLead g μ z) (fun z => signedCumulant μ z) x +
            joinSum J B Bᶜ (quarticLead g μ) (fun z => signedCumulant μ z - quarticLead g μ z) x) +
          (6 * g) ^ 2 * joinSum J B Bᶜ (star (pairMoment μ)) (star (pairMoment μ)) x := by
        rw [← join_mul, ← join_diff]
        exact (sub_add_cancel _ _).symm
      rw [middleSum, middle_sets hι, edgeOp_sub, h8]
      simp only [h10, h11, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      ring
    · have h9 : |18 * g ^ 2| = 18 * g ^ 2 := abs_of_pos (by positivity)
      have h10 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      have h11 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h9, h10, h11]
      simp only [sum_const, hcard, hι, nsmul_eq_mul]
      rw [hD, hL, hR]
      norm_num
      ring
  · have h0 (x : ι → X) : sexticLead g (bondLaw g J m 0) x = 18 * g ^ 2 * (20 * (signedCumulant (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -m) 0) (fun _ : Fin (2 * 1) => ()) *
        star (fun x y : X => if x = y then signedCumulant (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -m) 0) (fun _ : Fin (2 * 1) => ()) else 0) x)) := by
      rw [sexticLead, pairMoment_start hg]
      simp only [pairTree_diagonal, sum_const, hcard, nsmul_eq_mul]
      norm_num
    refine h.start (fun x i j hij => ?_) fun z => ?_
    · rw [h0, star_diagonal_zero _ x hij, bondLaw_zero, free_cumulant_eq_zero (ENNReal.ofReal_pos.2 hg) _ x hij]
      ring
    · have h4 := (hCv m h.mass g h.coupling).2.2.2
      have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
      have h5 := (star_diagonal_const (ι := ι) (signedCumulant (ferroLaw (ENNReal.ofReal g) 0 (fun _ _ : Unit => -m) 0) (fun _ : Fin (2 * 1) => ())) z).resolve_right
        (not_isEmpty_of_nonempty ι)
      rw [cumulant_const hg (n := 3) hι, h0, h5, hι]
      refine le_trans (le_of_eq (congrArg _ ?_)) (h4.trans (mul_le_mul_of_nonneg_right (le_abs_self Cv) (by positivity)))
      ring

end Phi44Eps.Proofs.FixedLength
