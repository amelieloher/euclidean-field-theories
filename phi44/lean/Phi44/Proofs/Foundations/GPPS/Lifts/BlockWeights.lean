module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Complete-block masses with labeled external endpoints -/

open Filter Phi44.GPPS
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Lifts

public theorem card_marks (N a : ℕ) (ha : a ≤ N) : (blockMarks N 0 a).card = a := by
  let e : Fin a ↪ Fin N := ⟨Fin.castLE ha, Fin.castLE_injective ha⟩
  have he : Finset.univ.map e = blockMarks N 0 a := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, blockMarks, Finset.mem_filter,
      zero_le, zero_add]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.isLt
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
  rw [← he]
  simp

private theorem reindex_degree {X : Type} (σ : Equiv.Perm X) (n : Current X) (x : X) :
    degree (n.mapDomain (Sym2.map σ)) (σ x) = degree n x := by
  classical
  unfold degree
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun e a b => by split <;> simp_all)]
  apply Finsupp.sum_congr
  intro e _
  simp [σ.injective.eq_iff, Sym2.isDiag_map σ.injective]

private theorem reindex_mass (g lam : ℝ) (N : ℕ) (S : Finset (Fin N))
    (σ : Equiv.Perm (Fin N)) :
    blockMass g lam N (S.map σ.toEmbedding) = blockMass g lam N S := by
  classical
  let e : Edge (Fin N) ≃ Edge (Fin N) :=
    ⟨Sym2.map σ, Sym2.map σ.symm, by intro x; induction x using Sym2.ind; simp,
      by intro x; induction x using Sym2.ind; simp⟩
  let E := Finsupp.equivCongrLeft (M := ℕ) e
  have h (n : Current (Fin N)) :
      isingWeight Finset.univ (S.map σ.toEmbedding) (blockCoupling g lam N) (E n) =
        isingWeight Finset.univ S (blockCoupling g lam N) n := by
    have hE : E n = n.mapDomain (Sym2.map σ) := Finsupp.equivMapDomain_eq_mapDomain e n
    unfold isingWeight
    rw [hE]
    congr 1
    · unfold IsingSources
      apply propext
      let P (x : Fin N) := Odd (degree (n.mapDomain (Sym2.map σ)) x) ↔
        x ∈ S.map σ.toEmbedding
      change (∀ x, P x) ↔ _
      have hP : (∀ x, P (σ x)) ↔ ∀ x, P x := (σ.surjective.forall (p := P)).symm
      rw [← hP]
      simp [P, reindex_degree]
    · unfold bondWeight
      have he : Function.Injective (Sym2.map σ) := e.injective
      rw [Finsupp.prod_mapDomain_index_inj he]
      apply Finsupp.prod_congr
      intro b _
      simp only [Finset.mem_univ, implies_true, ite_true, blockCoupling,
        Sym2.isDiag_map σ.injective]
  unfold blockMass
  rw [← E.tsum_eq]
  exact tsum_congr h

public theorem blockMass_eq_of_card (g lam : ℝ) {N : ℕ} {S T : Finset (Fin N)}
    (h : S.card = T.card) : blockMass g lam N S = blockMass g lam N T := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq T S h.symm
  rw [← hσ]
  exact reindex_mass g lam N T σ

public theorem scale_pos (g : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) :
    0 < spinScale g N := by
  unfold spinScale
  positivity

private theorem collision_scale (g : ℝ) :
    Tendsto (fun N => spinScale g N ^ 2 * (N : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hh := h.const_mul (((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [spinScale, mul_pow, ← Real.rpow_mul_natCast hn.le, mul_assoc]
  congr 1
  change (N : ℝ) ^ (-(1 / 2) : ℝ) = _
  symm
  calc
    _ = (N : ℝ) ^ (-(3 / 4) * (2 : ℕ) : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

/-- Toggle the marks according to the parity of the number of labels at each site. -/
@[expose] public noncomputable def toggleMarks {N : ℕ} {ι : Type} [Fintype ι]
    (S : Finset (Fin N)) (f : ι → Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i =>
    Odd ((if i ∈ S then 1 else 0) + (Finset.univ.filter fun j => f j = i).card)

private theorem toggle_cons {N d : ℕ} (S : Finset (Fin N)) (f : Fin (d + 1) → Fin N) :
    toggleMarks S f =
      toggleMarks (ι := Fin d) (if f 0 ∈ S then S.erase (f 0) else insert (f 0) S) (fun j => f j.succ) := by
  classical
  ext i
  have hc : (Finset.univ.filter fun j => f j = i).card =
      (if f 0 = i then 1 else 0) + (Finset.univ.filter fun j : Fin d => f j.succ = i).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [toggleMarks, Finset.mem_filter, Finset.mem_univ, true_and, hc]
  by_cases hi : f 0 = i
  · subst i
    by_cases hm : f 0 ∈ S
    · simp [hm, Nat.odd_iff]
      omega
    · simp [hm]
  · have hin : i ∈ (if f 0 ∈ S then S.erase (f 0) else insert (f 0) S) ↔ i ∈ S := by
      split <;> simp [Ne.symm hi]
    simp [hin, hi]

private theorem toggle_empty {N : ℕ} (S : Finset (Fin N)) (f : Fin 0 → Fin N) :
    toggleMarks S f = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [toggleMarks, hi]

/-- Endpoints are good when all are distinct and avoid the prescribed marks. -/
@[expose] public def GoodEndpoints {N : ℕ} {ι : Type}
    (S : Finset (Fin N)) (f : ι → Fin N) : Prop :=
  Function.Injective f ∧ ∀ j, f j ∉ S

private theorem card_toggle_of_good {N : ℕ} {ι : Type} [Fintype ι]
    {S : Finset (Fin N)} {f : ι → Fin N} (h : GoodEndpoints S f) :
    (toggleMarks S f).card = S.card + Fintype.card ι := by
  classical
  let e : ι ↪ Fin N := ⟨f, h.1⟩
  let T := Finset.univ.map e
  have hdis : Disjoint S T := Finset.disjoint_left.mpr fun i hi ht => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
    exact h.2 j hi
  have he : toggleMarks S f = S ∪ T := by
    ext i
    simp only [toggleMarks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, T]
    by_cases hT : i ∈ T
    · obtain ⟨j, _, hji⟩ := Finset.mem_map.mp hT
      have hji' : f j = i := hji
      have hf : (Finset.univ.filter fun j' => f j' = i) = {j} := by
        ext j'
        simp [← hji', h.1.eq_iff]
      have hS : i ∉ S := hji' ▸ h.2 j
      simpa [hf, hS] using (show i ∈ Finset.univ.map e from hT)
    · have hf : (Finset.univ.filter fun j => f j = i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hT (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      by_cases hS : i ∈ S <;> simp [hS, hf, show i ∉ Finset.univ.map e from hT]
  rw [he, Finset.card_union_of_disjoint hdis]
  simp [T]

@[expose] public noncomputable def radius (g : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (spinScale g N * N)

@[expose] public noncomputable def localMass (g lam : ℝ) (N a d : ℕ)
    (ok : (Fin d → Fin N) → Prop) : ℝ≥0∞ := by
  classical
  exact radius g N ^ a * ENNReal.ofReal (spinScale g N) ^ d *
    ∑ f : Fin d → Fin N, if ok f then
      blockMass g lam N (toggleMarks (blockMarks N 0 a) f) / blockMass g lam N ∅ else 0

private theorem radius_eq (g : ℝ) (N : ℕ) :
    radius g N = ENNReal.ofReal (spinScale g N) * (N : ℝ≥0∞) := by
  rw [radius, ENNReal.ofReal_mul' (Nat.cast_nonneg N)]
  simp

private theorem block_limit (h : Phi44.GPPSBlockMoments.Stmt)
    (g lam : ℝ) (hg : 0 < g) (p : ℕ) :
    Tendsto (fun N => radius g N ^ p *
      (blockMass g lam N (blockMarks N 0 p) / blockMass g lam N ∅))
      atTop (𝓝 (ENNReal.ofReal (singleMoment g lam p))) := by
  have hm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h g hg lam p).2.2.2
  apply hm.congr'
  filter_upwards [(h g hg lam p).2.2.1, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  have hfin : blockMass g lam N (blockMarks N 0 p) / blockMass g lam N ∅ ≠ ⊤ := by
    apply ENNReal.div_ne_top hN.2.2.2.2.ne
    exact hN.2.2.1.ne'
  have hr : 0 ≤ spinScale g N * (N : ℝ) :=
    mul_nonneg (scale_pos g hg N hpos).le (Nat.cast_nonneg N)
  rw [Function.comp_apply, ENNReal.ofReal_mul (pow_nonneg hr _),
    ENNReal.ofReal_pow hr, ENNReal.ofReal_toReal hfin]
  rfl

private noncomputable def endpointSum (g lam : ℝ) (N d : ℕ) (S : Finset (Fin N)) : ℝ≥0∞ :=
  ∑ f : Fin d → Fin N,
    blockMass g lam N (toggleMarks S f) / blockMass g lam N ∅

private theorem endpointSum_card (g lam : ℝ) {N d : ℕ} {S T : Finset (Fin N)}
    (h : S.card = T.card) : endpointSum g lam N d S = endpointSum g lam N d T := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S T h
  let E : (Fin d → Fin N) ≃ (Fin d → Fin N) := Equiv.piCongrRight fun _ => σ
  unfold endpointSum
  refine Fintype.sum_equiv E _ _ fun f => ?_
  have hmap : (toggleMarks S f).map σ.toEmbedding = toggleMarks T (E f) := by
    ext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [← hσ]
    simp [toggleMarks, E, σ.injective.eq_iff]
  rw [← hmap, reindex_mass]

private theorem endpointSum_step (g lam : ℝ) (N a d : ℕ) (ha : a < N) :
    endpointSum g lam N (d + 1) (blockMarks N 0 a) =
      (a : ℝ≥0∞) * endpointSum g lam N d (blockMarks N 0 (a - 1)) +
      ((N - a : ℕ) : ℝ≥0∞) * endpointSum g lam N d (blockMarks N 0 (a + 1)) := by
  classical
  let S := blockMarks N 0 a
  let T (i : Fin N) := if i ∈ S then S.erase i else insert i S
  let e := Fin.consEquiv (n := d) (fun _ => Fin N)
  have he : endpointSum g lam N (d + 1) S = ∑ i : Fin N, endpointSum g lam N d (T i) := by
    unfold endpointSum
    rw [← Fintype.sum_prod_type (f := fun z : Fin N × (Fin d → Fin N) =>
      blockMass g lam N (toggleMarks (T z.1) z.2) / blockMass g lam N ∅)]
    refine Fintype.sum_equiv e.symm _ _ fun f => ?_
    have hf := toggle_cons S f
    simp only [e, Fin.consEquiv, Equiv.coe_fn_symm_mk, hf, T]
    rfl
  have hsize : S.card = a := card_marks N a ha.le
  have ht (i : Fin N) :
      endpointSum g lam N d (T i) = if i ∈ S then
        endpointSum g lam N d (blockMarks N 0 (a - 1))
        else endpointSum g lam N d (blockMarks N 0 (a + 1)) := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      apply endpointSum_card
      dsimp only [T]
      rw [ite_eq_left hi, Finset.card_erase_of_mem hi, hsize, card_marks _ _ (by omega)]
    · rw [ite_eq_right hi]
      apply endpointSum_card
      dsimp only [T]
      rw [ite_eq_right hi, Finset.card_insert_of_notMem hi, hsize, card_marks _ _ ha]
  rw [he]
  simp only [ht, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, hsize]
  rw [show (Finset.univ.filter fun i => i ∉ S) = Sᶜ by ext i; simp]
  simp [Finset.card_compl, hsize]

private theorem local_all_eq (g lam : ℝ) (N a d : ℕ) :
    localMass g lam N a d (fun _ => True) =
      radius g N ^ a * ENNReal.ofReal (spinScale g N) ^ d *
        endpointSum g lam N d (blockMarks N 0 a) := by
  simp [localMass, endpointSum]

private theorem local_all_step (g lam : ℝ) (N a d : ℕ) (ha : a < N) :
    localMass g lam N a (d + 1) (fun _ => True) =
      (ENNReal.ofReal (spinScale g N) ^ 2 * (N : ℝ≥0∞) * a) *
        localMass g lam N (a - 1) d (fun _ => True) +
      (((N - a : ℕ) : ℝ≥0∞) / N) * localMass g lam N (a + 1) d (fun _ => True) := by
  simp only [local_all_eq]
  rw [endpointSum_step g lam N a d ha, mul_add]
  congr 1
  · cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.succ_sub_one]
      rw [pow_succ (radius g N) a, radius_eq, pow_succ _ d]
      ring
  · have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [pow_succ (radius g N) a, radius_eq, pow_succ _ d]
    calc
      _ = ((((N - a : ℕ) : ℝ≥0∞) / N) * (N : ℝ≥0∞)) *
          ((ENNReal.ofReal (spinScale g N) * N) ^ a *
            ENNReal.ofReal (spinScale g N) ^ (d + 1) *
            endpointSum g lam N d (blockMarks N 0 (a + 1))) := by
        rw [ENNReal.div_mul_cancel hn (by simp), pow_succ _ d]
        ring
      _ = _ := by rw [pow_succ _ d]; ring

private theorem frac_limit (a : ℕ) :
    Tendsto (fun N : ℕ => (((N - a : ℕ) : ℝ≥0∞) / N)) atTop (𝓝 1) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hf := (tendsto_const_nhds (x := (1 : ℝ))).sub (hn.const_div_atTop (a : ℝ))
  simp only [sub_zero] at hf
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf
  simp only [ENNReal.ofReal_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop a] with N hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Function.comp_apply, show 1 - (a : ℝ) / N = ((N - a : ℕ) : ℝ) / N by
    rw [Nat.cast_sub hN.le]; field_simp]
  rw [ENNReal.ofReal_div_of_pos hpos]
  simp

private theorem collision_limit (g : ℝ) (hg : 0 < g) (a : ℕ) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (spinScale g N) ^ 2 * (N : ℝ≥0∞) * a)
      atTop (𝓝 0) := by
  have hh := (collision_scale g).mul_const (a : ℝ)
  simp only [zero_mul] at hh
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  simp only [ENNReal.ofReal_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  simp only [Function.comp_apply, ENNReal.ofReal_mul' (Nat.cast_nonneg _),
    ENNReal.ofReal_pow (scale_pos g hg N hN).le, ENNReal.ofReal_natCast]

/-- Summing over all endpoint assignments has the same limit as a moment on
distinct sites. The repeated-site term of the recurrence has factor c_N² N. -/
public theorem local_all_limit (h : Phi44.GPPSBlockMoments.Stmt)
    (g lam : ℝ) (hg : 0 < g) (a d : ℕ) :
    Tendsto (fun N => localMass g lam N a d (fun _ => True)) atTop
      (𝓝 (ENNReal.ofReal (singleMoment g lam (a + d)))) := by
  induction d generalizing a with
  | zero =>
    simpa [local_all_eq, endpointSum, toggle_empty] using block_limit h g lam hg a
  | succ d ih =>
    have h₁ := ENNReal.Tendsto.mul (collision_limit g hg a) (Or.inr ENNReal.ofReal_ne_top)
      (ih (a - 1)) (Or.inr (by simp))
    have h₂ := ENNReal.Tendsto.mul (frac_limit a) (Or.inl one_ne_zero) (ih (a + 1)) (Or.inr (by simp))
    have ht := h₁.add h₂
    simp only [zero_mul, one_mul, zero_add] at ht
    rw [show a + 1 + d = a + (d + 1) by omega] at ht
    apply ht.congr'
    exact (eventually_gt_atTop a).mono fun N hN => (local_all_step g lam N a d hN).symm

private theorem good_count {N a d : ℕ} (hN : a ≤ N) :
    Nat.card {f : Fin d → Fin N // GoodEndpoints (blockMarks N 0 a) f} =
      (N - a).descFactorial d := by
  classical
  let S := blockMarks N 0 a
  let e : {f : Fin d → Fin N // GoodEndpoints S f} ≃ (Fin d ↪ (Sᶜ : Finset (Fin N))) :=
    { toFun := fun f => ⟨fun j => ⟨f.val j, Finset.mem_compl.mpr (f.property.2 j)⟩,
          fun _ _ he => f.property.1 (congrArg Subtype.val he)⟩
      invFun := fun f => ⟨fun j => f j, ⟨fun _ _ he => f.injective (Subtype.ext he),
        fun j => Finset.mem_compl.mp (f j).property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rw [show S.card = a from card_marks N a hN]

private theorem good_sum_eq (g lam : ℝ) (N a d : ℕ) (hN : a + d ≤ N) :
    localMass g lam N a d (GoodEndpoints (blockMarks N 0 a)) =
      radius g N ^ a * ENNReal.ofReal (spinScale g N) ^ d *
        (((N - a).descFactorial d : ℝ≥0∞) *
          (blockMass g lam N (blockMarks N 0 (a + d)) / blockMass g lam N ∅)) := by
  classical
  unfold localMass
  congr 1
  rw [← Finset.sum_filter]
  have h (f : Fin d → Fin N)
      (hf : f ∈ Finset.univ.filter (GoodEndpoints (blockMarks N 0 a))) :
      blockMass g lam N (toggleMarks (blockMarks N 0 a) f) =
        blockMass g lam N (blockMarks N 0 (a + d)) := by
    apply blockMass_eq_of_card
    rw [card_toggle_of_good (Finset.mem_filter.mp hf).2, card_marks _ _ (by omega),
      card_marks _ _ hN, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun f hf => congrArg (· / blockMass g lam N ∅) (h f hf),
    Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    good_count (show a ≤ N by omega)]

private theorem desc_ratio_limit (a d : ℕ) :
    Tendsto (fun N : ℕ => ((N - a).descFactorial d : ℝ≥0∞) / (N : ℝ≥0∞) ^ d)
      atTop (𝓝 1) := by
  have hprod : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range d, ((N - (a + i) : ℕ) : ℝ≥0∞) / N)
      atTop (𝓝 (∏ _ ∈ Finset.range d, (1 : ℝ≥0∞))) :=
    ENNReal.tendsto_finsetProd_of_ne_top (Finset.range d)
      (fun i _ => frac_limit (a + i)) (fun _ _ => by simp)
  simp only [Finset.prod_const_one] at hprod
  apply hprod.congr
  intro N
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  simp only [Nat.sub_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, ENNReal.inv_pow]

/-- Injections avoiding the marked sites give the falling-factorial correction
to the leading power of N in the good count. -/
public theorem local_good_limit (h : Phi44.GPPSBlockMoments.Stmt)
    (g lam : ℝ) (hg : 0 < g) (a d : ℕ) :
    Tendsto (fun N => localMass g lam N a d (GoodEndpoints (blockMarks N 0 a))) atTop
      (𝓝 (ENNReal.ofReal (singleMoment g lam (a + d)))) := by
  have ht := ENNReal.Tendsto.mul (desc_ratio_limit a d) (Or.inl one_ne_zero)
    (block_limit h g lam hg (a + d)) (Or.inr (by simp))
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (a + d), eventually_gt_atTop (0 : ℕ)] with N hN hpos
  rw [good_sum_eq g lam N a d hN, pow_add, radius_eq, mul_pow]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc : ((N - a).descFactorial d : ℝ≥0∞) / (N : ℝ≥0∞) ^ d * (N : ℝ≥0∞) ^ d =
      ((N - a).descFactorial d : ℝ≥0∞) :=
    ENNReal.div_mul_cancel (pow_ne_zero _ hN0) (by simp)
  generalize ENNReal.ofReal (spinScale g N) = c
  generalize blockMass g lam N (blockMarks N 0 (a + d)) / blockMass g lam N ∅ = m
  conv_rhs => rw [← hc]
  rw [mul_pow]
  ring

end Phi44.Proofs.GPPS.Lifts
