module

public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Proofs.Hist.WordCount.Factors
public import SigmaModel.Proofs.Hist.WordCount.Count

/-!
# `HistoryWordCount.Stmt` (u.hist.count, P2:L2022–2036)

The count of the histories with `k` failures through a site (`e.hist.count`), the size of their
site sets and the bounds of their local weights. All three are exponential in `k` with a rate
`M` which is a power of `1 + log b`.
-/

public section

open MeasureTheory
open scoped ENNReal
open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryWordCount

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ}

/-- A common polylogarithmic bound of the radii and degrees of one step. -/
private noncomputable def size (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) : ℕ :=
  ⌊C⌋₊ * (17 * radius d C P) ^ 2

omit [DecidableEq X] [DecidableEq Y] in
private theorem size_facts (hp : RuleProperties d C P c₀ cPath) :
    1 ≤ radius d C P ∧ degree d C P ≤ size d C P ∧
      ⌊C⌋₊ * (12 * radius d C P + 1) ^ 2 ≤ size d C P ∧
      ⌊C⌋₊ * (16 * radius d C P + 1) ^ 2 ≤ size d C P ∧
      ⌊C⌋₊ ≤ size d C P ∧ 289 * radius d C P ^ 2 ≤ size d C P ∧
      (size d C P : ℝ) ≤ 1156 * C ^ 3 * (1 + Real.log d.b) ^ (2 * P) := by
  have hC : 1 ≤ C := hp.positive.1
  have hb : 1 ≤ d.b := hp.positive.2.1
  have hL : 1 ≤ 1 + Real.log d.b := le_add_of_nonneg_right (Real.log_nonneg hb)
  have hCL : 1 ≤ logarithmic C P d.b := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have hD : 1 ≤ radius d C P := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le one_pos hCL)
  have hK : 1 ≤ ⌊C⌋₊ := Nat.one_le_floor_iff C |>.mpr hC
  set D := radius d C P with hDdef
  have hmono : ∀ a : ℕ, a ≤ 17 * D → ⌊C⌋₊ * a ^ 2 ≤ size d C P := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hDdef ▸ ha) 2)
  have h289 : 289 * D ^ 2 ≤ size d C P := by
    have e : size d C P = ⌊C⌋₊ * (289 * D ^ 2) := by
      unfold size
      rw [← hDdef]
      ring
    rw [e]
    exact Nat.le_mul_of_pos_left _ hK
  refine ⟨hD, hmono _ (by omega), hmono _ (by omega), hmono _ (by omega), ?_, h289, ?_⟩
  · refine le_trans (Nat.le_mul_of_pos_right _ ?_) le_rfl
    exact pow_pos (by omega) 2
  have hDr : (D : ℝ) ≤ 2 * logarithmic C P d.b := by
    have := Nat.ceil_lt_add_one (show 0 ≤ logarithmic C P d.b by linarith)
    change (D : ℝ) < logarithmic C P d.b + 1 at this
    linarith
  have hKr : (⌊C⌋₊ : ℝ) ≤ C := Nat.floor_le (by linarith)
  unfold size
  rw [← hDdef]
  push_cast
  calc (⌊C⌋₊ : ℝ) * (17 * (D : ℝ)) ^ 2
      ≤ C * (17 * (2 * logarithmic C P d.b)) ^ 2 := by
        refine mul_le_mul hKr ?_ (by positivity) (by linarith)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 1156 * C ^ 3 * (1 + Real.log d.b) ^ (2 * P) := by
        unfold logarithmic
        rw [show 2 * P = P * 2 from mul_comm _ _, pow_mul]
        ring

/-- A natural number is at most its exponential. -/
private theorem le_exp_self (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

omit [DecidableEq X] [DecidableEq Y] in
private theorem count_le (hp : RuleProperties d C P c₀ cPath) (x : Site R R) {k : ℕ}
    (hk : 1 ≤ k) :
    historyReference (rules := d.rules) (budget := d.budget) d.cap
        {g | x ∈ g.sites ∧ g.1.count = k} ≤
      ENNReal.ofReal (Real.exp (6 * size d C P * k)) := by
  obtain ⟨hD, hdeg, h12, h16, -, h289, -⟩ := size_facts hp
  refine (reference_count hp x k).trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  set Z := size d C P with hZ
  have hZ1 : 1 ≤ Z := le_trans (Nat.mul_pos (by norm_num) (pow_pos hD 2)) h289
  have hnat : ⌊C⌋₊ * (12 * radius d C P + 1) ^ 2 *
        (⌊C⌋₊ * (16 * radius d C P + 1) ^ 2) ^ (2 * k) * 2 ^ (2 * k * degree d C P + 1) ≤
      Z * Z ^ (2 * k) * 2 ^ (2 * k * Z + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul h12 (Nat.pow_le_pow_left h16 _))
      (Nat.pow_le_pow_right (by norm_num)
        (Nat.succ_le_succ (Nat.mul_le_mul_left _ hdeg)))
  refine (Nat.cast_le.mpr hnat).trans ?_
  push_cast
  have hZe : (Z : ℝ) ≤ Real.exp Z := le_exp_self _
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h1 : (Z : ℝ) ^ (2 * k) ≤ Real.exp ((2 * k : ℕ) * (Z : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hZe _
  have h2 : (2 : ℝ) ^ (2 * k * Z + 1) ≤ Real.exp ((2 * k * Z + 1 : ℕ) : ℝ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) h2e _
  refine (mul_le_mul (mul_le_mul hZe h1 (by positivity) (Real.exp_nonneg _)) h2
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have hZr : (1 : ℝ) ≤ Z := by exact_mod_cast hZ1
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (Z : ℝ) ≤ Z * k := le_mul_of_one_le_right (by positivity) hkr
  nlinarith

omit [DecidableEq X] [DecidableEq Y] in
private theorem size_le (hp : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.IsHistory d.cap) :
    g.sites.card + setDiameter g.sites ≤ 2 * size d C P ^ 2 * g.1.count := by
  obtain ⟨hD, hdeg, -, -, -, h289, -⟩ := size_facts hp
  set Z := size d C P with hZ
  set D := radius d C P with hDdef
  refine (sites_size hp hg).trans ?_
  have h1 : (2 * D + 1) ^ 2 ≤ Z := by
    refine le_trans ?_ h289
    have : (2 * D + 1) ^ 2 ≤ (3 * D) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [mul_pow] at this
    exact this.trans (Nat.mul_le_mul_right _ (by norm_num))
  have h2 : 44 * D ≤ Z := by
    refine le_trans ?_ h289
    rw [sq]
    exact Nat.mul_le_mul (by norm_num) (Nat.le_mul_of_pos_left _ hD)
  have h3 : g.1.count * degree d C P * (2 * D + 1) ^ 2 ≤ g.1.count * Z * Z :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hdeg) h1
  have h4 : 44 * D * g.1.count ≤ Z * Z * g.1.count :=
    Nat.mul_le_mul_right _ (h2.trans (Nat.le_mul_of_pos_left _ (by omega)))
  refine (Nat.add_le_add h3 h4).trans_eq ?_
  ring

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_cutoffs_le (hp : RuleProperties d C P c₀ cPath) (g : d.Word) :
    (d.cutoffsFor g).card ≤ g.1.count * ⌊C⌋₊ := by
  classical
  have h : d.cutoffsFor g ⊆ g.1.failures.biUnion fun j =>
      Finset.univ.filter fun z => (d.cutoffPatch z ∩ (d.rules j).moving).Nonempty := by
    intro z hz
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨hxz, hxg⟩ := Finset.mem_inter.mp hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxg
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x, Finset.mem_inter.mpr ⟨hxz, hxj⟩⟩⟩
  refine (Finset.card_le_card h).trans ((Finset.card_biUnion_le_card_mul _ _ ⌊C⌋₊
    fun j _ => Nat.le_floor (hp.cutoffCount j)).trans (Nat.mul_le_mul_right _ ?_))
  unfold Shape.failures Shape.count
  exact Finset.card_image_le

/-- P2:L2033–2036. -/
private theorem weight_le (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {g : d.Word} (hg : g.IsHistory d.cap) (r : State X Y n) {m : ℕ} (hm : m ≤ 9)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |jointJet (d.localWeight g) r I v| ≤
      Real.exp ((5 * size d C P * (C + 9) + 18 * size d C P * compCost C + 9 * C +
        9 * P * (1 + Real.log d.b)) * g.1.count) := by
  have hC : 1 ≤ C := hp.positive.1
  have hb : 1 ≤ d.b := hp.positive.2.1
  have hA : 1 ≤ compCost C := one_le_compCost (by linarith)
  obtain ⟨-, hdeg, -, -, hK, -, -⟩ := size_facts hp
  refine ((localWeight_jets hp hs g).2 r m hm I v hv).trans ?_
  set Z := size d C P with hZ
  set ℓ := g.1.2.1.val with hℓ
  set t := g.1.count with ht
  set N := 2 * ℓ + (d.cutoffsFor g).card with hN
  set A := compCost C with hAdef
  have hℓZ : ℓ ≤ 2 * t * Z := (length_le hp hg).trans (Nat.mul_le_mul_left _ hdeg)
  have hNZ : N ≤ 5 * Z * t := by
    have h1 := (card_cutoffs_le hp g).trans (Nat.mul_le_mul_left _ hK)
    have e : 5 * Z * t = 2 * (2 * t * Z) + t * Z := by ring
    rw [e]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hℓZ) h1
  have hℓr : (ℓ : ℝ) ≤ 2 * t * Z := by exact_mod_cast hℓZ
  have hNr : (N : ℝ) ≤ 5 * Z * t := by exact_mod_cast hNZ
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast HistoryBirthRates.count_pos hg
  have hbP : d.b ^ P ≤ Real.exp (P * (1 + Real.log d.b)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith) ?_ _
    rw [Real.exp_add, Real.exp_log (by linarith)]
    exact le_mul_of_one_le_left (by linarith) (Real.one_le_exp zero_le_one)
  have hAℓ : A ^ ℓ ≤ Real.exp (ℓ * A) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (le_exp_self _) _
  have hCN : C ^ N ≤ Real.exp (N * C) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (le_exp_self _) _
  have hX : (N : ℝ) * (A ^ ℓ * (C * d.b ^ P)) ≤
      Real.exp (N + (ℓ * A + (C + P * (1 + Real.log d.b)))) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have h0 : (0 : ℝ) ≤ A ^ ℓ * (C * d.b ^ P) :=
      mul_nonneg (pow_nonneg (by linarith) _)
        (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
    refine mul_le_mul (le_exp_self _) ?_ h0 (Real.exp_nonneg _)
    refine mul_le_mul hAℓ ?_ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      (Real.exp_nonneg _)
    exact mul_le_mul (le_exp_self _) hbP (pow_nonneg (by linarith) _) (Real.exp_nonneg _)
  set E := (N : ℝ) + (ℓ * A + (C + P * (1 + Real.log d.b))) with hE
  have hL : 0 ≤ 1 + Real.log d.b := by linarith [Real.log_nonneg hb]
  have hE0 : 0 ≤ E :=
    add_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hL)))
  have hXm : ((N : ℝ) * (A ^ ℓ * (C * d.b ^ P))) ^ m ≤ Real.exp (9 * E) := by
    have h0 : (0 : ℝ) ≤ N * (A ^ ℓ * (C * d.b ^ P)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _)
        (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)))
    refine (pow_le_pow_left₀ h0 hX m).trans ?_
    refine (pow_le_pow_right₀ (Real.one_le_exp hE0) hm).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  refine (mul_le_mul hCN hXm (pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (by linarith) _)
      (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)))) _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, hE]
  have h1 : (N : ℝ) * (C + 9) ≤ 5 * Z * t * (C + 9) :=
    mul_le_mul_of_nonneg_right hNr (by linarith)
  have h2 : (ℓ : ℝ) * A ≤ 2 * t * Z * A := mul_le_mul_of_nonneg_right hℓr (by linarith)
  have h3 : C ≤ C * t := le_mul_of_one_le_right (by linarith) htr
  have h4 : (P : ℝ) * (1 + Real.log d.b) ≤ P * (1 + Real.log d.b) * t :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hL) htr
  linear_combination h1 + 9 * h2 + 9 * h3 + 9 * h4

end SigmaModel.HistoryWordCount

namespace SigmaModel

open HistoryWordCount

/-- u.hist.count, P2:L2022–2036. -/
theorem HistoryWordCount.proof : HistoryWordCount.Stmt := by
  intro n _ C P c₀ cPath hC _ _
  have hA : 1 ≤ compCost C := one_le_compCost (by linarith)
  set Z₀ : ℝ := 1156 * C ^ 3 with hZ₀
  have hZ1 : 1 ≤ Z₀ := by
    have : (1 : ℝ) ≤ C ^ 3 := one_le_pow₀ hC
    linarith
  set B : ℝ := 6 * Z₀ + 2 * Z₀ ^ 2 + 5 * Z₀ * (C + 9) + 18 * Z₀ * compCost C + 9 * C + 9 * P
    with hB
  have h1 : 0 ≤ 6 * Z₀ := by linarith
  have h2 : 0 ≤ 2 * Z₀ ^ 2 := by positivity
  have h3 : 0 ≤ 5 * Z₀ * (C + 9) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ 18 * Z₀ * compCost C := mul_nonneg (by linarith) (by linarith)
  have h5 : (0 : ℝ) ≤ 9 * P := by positivity
  refine ⟨B, 4 * P + 1, 1, by linarith, le_rfl, ?_⟩
  intro R _ _ X Y J _ _ _ _ _ _ d _ hp hs
  dsimp only
  have hb : 1 ≤ d.b := hp.positive.2.1
  set L := 1 + Real.log d.b with hL
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg hb)
  have hM : logarithmic B (4 * P + 1) d.b = B * L ^ (4 * P + 1) := rfl
  obtain ⟨-, -, -, -, -, -, hZ⟩ := size_facts hp
  rw [← hL, ← hZ₀] at hZ
  set Z := size d C P with hZdef
  have hpow : ∀ k ≤ 4 * P + 1, L ^ k ≤ L ^ (4 * P + 1) := fun k hk => pow_le_pow_right₀ hL1 hk
  have hL2 : (Z : ℝ) ≤ Z₀ * L ^ (4 * P + 1) :=
    hZ.trans (mul_le_mul_of_nonneg_left (hpow _ (by omega)) (by linarith))
  have hQ0 : 0 ≤ L ^ (4 * P + 1) := pow_nonneg (by linarith) _
  refine ⟨fun x k hk => ?_, fun g hg => ?_⟩
  · refine (count_le hp x hk).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    rw [hM]
    have h6 : 6 * Z₀ ≤ B := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hQ0
    linear_combination 6 * hL2 + h7
  have hsm := (localWeight_jets hp hs g).1
  refine ⟨?_, ?_, hsm, fun r m I v hm hv => ?_⟩
  · obtain ⟨j, hj⟩ := hg.2.1.1
    obtain ⟨x, hx⟩ := (hp.moving j).1
    exact ⟨x, HistoryBirthRates.patch_subset_sites g (HistoryBirthRates.failures_subset hg hj)
      ((hp.locality j).1 hx)⟩
  · have h := Nat.cast_le (α := ℝ).mpr (size_le hp hg)
    push_cast at h ⊢
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [hM, ← hZdef]
    have h6 : 2 * Z₀ ^ 2 ≤ B := by linarith
    have h7 : (Z : ℝ) ^ 2 ≤ Z₀ ^ 2 * L ^ (4 * P + 1) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ 2).trans ?_
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (hpow _ (by omega)) (sq_nonneg _)
    have h8 := mul_le_mul_of_nonneg_right h6 hQ0
    linear_combination 2 * h7 + h8
  · refine (weight_le hp hs hg r hm I v hv).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
    rw [hM, ← hL, ← hZdef]
    have h6 : 5 * Z₀ * (C + 9) + 18 * Z₀ * compCost C + 9 * C + 9 * P ≤ B := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hQ0
    have h8 : 5 * (Z : ℝ) * (C + 9) ≤ 5 * (Z₀ * L ^ (4 * P + 1)) * (C + 9) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h9 : 18 * (Z : ℝ) * compCost C ≤ 18 * (Z₀ * L ^ (4 * P + 1)) * compCost C :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h10 : 9 * C ≤ 9 * C * L ^ (4 * P + 1) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL1)
    have h11 : 9 * (P : ℝ) * L ≤ 9 * P * L ^ (4 * P + 1) :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hL1 (by omega)) h5
    linear_combination h7 + h8 + h9 + h10 + h11

end SigmaModel
