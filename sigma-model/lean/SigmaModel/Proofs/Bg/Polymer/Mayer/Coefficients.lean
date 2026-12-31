module

public import SigmaModel.Proofs.Bg.Polymer.Mayer.FiniteGas
public import SigmaModel.Proofs.Bg.Polymer.Mayer.Partition
public import SigmaModel.Proofs.Bg.Polymer.Mayer.Series
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The rooted convolution for MayerUrsell

At L1712, group components by the block containing the distinguished position, and count
choices of the other positions in that block. The factor n! is the ordered-tuple divisor.
-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg.Mayer

open Polymer Finset

variable {P B V : Type*} [Fintype P] [Fintype V] (supp : P → Finset B) (z : P → ℂ)

private noncomputable def splitLabelings (D : Finset V) :
    (V → P) ≃ ((D → P) × ((Dᶜ : Finset V) → P)) where
  toFun x := (fun i => x i, fun i => x i)
  invFun y i := if hi : i ∈ D then y.1 ⟨i, hi⟩ else y.2 ⟨i, mem_compl.mpr hi⟩
  left_inv x := by
    funext i
    by_cases hi : i ∈ D <;> simp [hi]
  right_inv y := by
    apply Prod.ext <;> funext i
    · exact dite_eq_left i.property
    · exact dite_eq_right (mem_compl.mp i.property)

omit [Fintype P] [Fintype V] in
private theorem labeledGraph_induce (D : Finset V) (x : V → P) :
    (labeledGraph supp x).induce (D : Set V) =
      labeledGraph supp (fun i : D => x i) := by
  ext i j
  change (labeledGraph supp x).Adj (i : V) j ↔ _
  simp only [labeledGraph_adj, Subtype.coe_ne_coe]

private theorem rooted_block_factor (D : Finset V) :
    (∑ x : V → P, (ursell ((labeledGraph supp x).induce (D : Set V)) : ℂ) *
      hardCore ((labeledGraph supp x).induce ((Dᶜ : Finset V) : Set V)) * ∏ i, z (x i)) =
      connectedRaw (V := D) supp z * gasRaw (V := ↥(Dᶜ : Finset V)) supp z := by
  let f (y : (D → P) × ((Dᶜ : Finset V) → P)) :=
    ((ursell (labeledGraph supp y.1) : ℂ) * ∏ i, z (y.1 i)) *
      (hardCore (labeledGraph supp y.2) * ∏ i, z (y.2 i))
  have hs : (∑ y, f y) =
      connectedRaw (V := D) supp z * gasRaw (V := ↥(Dᶜ : Finset V)) supp z := by
    rw [Fintype.sum_prod_type, connectedRaw, gasRaw, sum_mul_sum]
    refine sum_congr (by ext x; simp) (fun x _ => ?_)
    refine sum_congr (by ext y; simp) (fun y _ => ?_)
    dsimp only [f]
  refine Eq.trans ?_ hs
  refine Fintype.sum_equiv (splitLabelings D) _ _ (fun x => ?_)
  have hprod : (∏ i, z (x i)) = (∏ i : D, z (x i)) * ∏ i : (Dᶜ : Finset V), z (x i) := by
    calc
      _ = (∏ i ∈ D, z (x i)) * ∏ i ∈ Dᶜ, z (x i) :=
        (prod_compl_mul_prod D (fun i => z (x i))).symm.trans (mul_comm _ _)
      _ = _ := congrArg₂ (· * ·) (prod_subtype D (fun _ => Iff.rfl) (fun i => z (x i)))
        (prod_subtype Dᶜ (fun _ => Iff.rfl) (fun i => z (x i)))
  simp only [labeledGraph_induce, hprod]
  change (ursell (labeledGraph supp (fun i : D => x i)) : ℂ) *
    hardCore (labeledGraph supp (fun i : (Dᶜ : Finset V) => x i)) *
      ((∏ i : D, z (x i)) * ∏ i : (Dᶜ : Finset V), z (x i)) = _
  dsimp only [splitLabelings, Equiv.coe_fn_mk, f]
  ring

private theorem sum_label_reindex {W : Type*} [Fintype W] (e : V ≃ W)
    (f : SimpleGraph V → ℂ) (g : SimpleGraph W → ℂ)
    (hf : ∀ G H, (G ≃g H) → f G = g H) :
    (∑ x : V → P, f (labeledGraph supp x) * ∏ i, z (x i)) =
      ∑ x : W → P, g (labeledGraph supp x) * ∏ i, z (x i) := by
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl P)) _ _ (fun x => ?_)
  change g (labeledGraph supp x) * (∏ i, z (x i)) =
    f (labeledGraph supp (x ∘ e)) * (∏ i, z (x (e i)))
  rw [hf _ _ (labeledGraphIso supp e x),
    Fintype.prod_equiv e (fun i => z (x (e i))) (fun i => z (x i)) (fun _ => rfl)]

private theorem num_rooted_blocks (n m : ℕ) [DecidableEq (Fin (n + 1))] :
    ((univ : Finset (Fin (n + 1))).powerset.filter
      (fun D => (0 : Fin (n + 1)) ∈ D ∧ D.card = m + 1)).card = n.choose m := by
  let s : Finset (Fin (n + 1)) := {0}
  have he : (univ : Finset (Fin (n + 1))).powerset.filter
      (fun D => (0 : Fin (n + 1)) ∈ D ∧ D.card = m + 1) =
      ((univ : Finset (Fin (n + 1))).powersetCard (m + 1)).filter (s ⊆ ·) := by
    ext D
    simp [s, mem_powersetCard, and_comm]
  rw [he, filter_powersetCard_subset _ _ _ (subset_univ s) (by simp [s])]
  have hinj : Set.InjOn (fun D : Finset (Fin (n + 1)) => D ∪ s)
      ↑((univ \ s).powersetCard (m + 1 - s.card)) := by
    intro D hd E he h
    have hD := (mem_powersetCard.mp hd).1
    have hE := (mem_powersetCard.mp he).1
    have hcancel (U : Finset (Fin (n + 1))) (hU : U ⊆ univ \ s) : (U ∪ s) \ s = U := by
      ext i
      have hh (hi : i ∈ U) : i ∉ s := (mem_sdiff.mp (hU hi)).2
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun hi => ⟨Or.inl hi, hh hi⟩⟩
    have := congrArg (fun U => U \ s) h
    simpa only [hcancel D hD, hcancel E hE] using this
  rw [card_image_of_injOn hinj, card_powersetCard, ← compl_eq_univ_sdiff, card_compl]
  simp [s]

private theorem gasRaw_root (expand : UrsellGraphExpansion.Stmt.{0}) (n : ℕ) :
    gasRaw (V := Fin (n + 1)) supp z =
      ∑ m ∈ range (n + 1), (n.choose m : ℂ) *
        (connectedRaw (V := Fin (m + 1)) supp z * gasRaw (V := Fin (n - m)) supp z) := by
  let _ : DecidableEq (Fin (n + 1)) := fun i j => Classical.propDecidable (i = j)
  let T := (univ : Finset (Fin (n + 1))).powerset.filter (fun D => (0 : Fin (n + 1)) ∈ D)
  let w (m : ℕ) := connectedRaw (V := Fin (m + 1)) supp z * gasRaw (V := Fin (n - m)) supp z
  have hsplit : gasRaw (V := Fin (n + 1)) supp z =
      ∑ D ∈ T, connectedRaw (V := D) supp z * gasRaw (V := ↥(Dᶜ : Finset _)) supp z := by
    conv_lhs => unfold gasRaw
    simp_rw [hardCore_root expand (r := (0 : Fin (n + 1))), sum_mul]
    rw [sum_comm]
    exact sum_congr (by ext D; simp [T]) (fun D _ => rooted_block_factor supp z D)
  rw [hsplit]
  have hcard (D : Finset (Fin (n + 1))) (hD : D ∈ T) :
      1 ≤ D.card ∧ D.card ≤ n + 1 := by
    refine ⟨card_pos.mpr ⟨0, (mem_filter.mp hD).2⟩, ?_⟩
    simpa using (card_le_univ (s := D))
  have hweight (D : Finset (Fin (n + 1))) (hD : D ∈ T) :
      connectedRaw (V := D) supp z * gasRaw (V := ↥(Dᶜ : Finset _)) supp z =
        w (D.card - 1) := by
    have h₁ : D.card = D.card - 1 + 1 := by
      have := (hcard D hD).1
      omega
    have h₂ : (Dᶜ : Finset _).card = n - (D.card - 1) := by
      rw [card_compl, Fintype.card_fin]
      omega
    have hc := sum_label_reindex supp z (D.equivFinOfCardEq h₁)
      (fun G => (ursell G : ℂ)) (fun G => (ursell G : ℂ))
      (fun _ _ e => congrArg (fun u : ℤ => (u : ℂ)) (ursell_iso e))
    have hg := sum_label_reindex supp z (Finset.equivFinOfCardEq h₂)
      hardCore hardCore (fun _ _ e => hardCore_iso e)
    exact congrArg₂ (· * ·) hc hg
  rw [sum_congr rfl hweight]
  have hmaps (D : Finset (Fin (n + 1))) (hD : D ∈ T) : D.card - 1 ∈ range (n + 1) := by
    have := hcard D hD
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps (fun D => w (D.card - 1))]
  refine sum_congr rfl (fun m _ => ?_)
  have he : T.filter (fun D => D.card - 1 = m) =
      (univ : Finset (Fin (n + 1))).powerset.filter (fun D => 0 ∈ D ∧ D.card = m + 1) := by
    ext D
    simp only [T, filter_filter, mem_filter]
    constructor
    · rintro ⟨hu, hr, hd⟩
      have : 0 < D.card := card_pos.mpr ⟨0, hr⟩
      exact ⟨hu, hr, by omega⟩
    · rintro ⟨hu, hr, hd⟩
      exact ⟨hu, hr, by omega⟩
  calc
    _ = ∑ D ∈ T.filter (fun D => D.card - 1 = m), w m := by
      exact sum_congr rfl (fun D hD => congrArg w (mem_filter.mp hD).2)
    _ = (n.choose m : ℂ) * w m := by
      rw [he, sum_const, num_rooted_blocks, nsmul_eq_mul]

/-- The length coefficient of the ordered gas sum. -/
@[expose] noncomputable def gasCoeff (n : ℕ) : ℂ :=
  gasRaw (V := Fin n) supp z / (n.factorial : ℂ)

/-- The connected length coefficient, with degree zero omitted. -/
@[expose] noncomputable def logCoeff : ℕ → ℂ
  | 0 => 0
  | n + 1 => connectedRaw (V := Fin (n + 1)) supp z / ((n + 1).factorial : ℂ)

private theorem factorial_cast_ne_zero (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by
  exact_mod_cast n.factorial_ne_zero

/-- The distinguished-block recurrence with the factorial divisors restored. -/
theorem gasCoeff_recurrence (expand : UrsellGraphExpansion.Stmt.{0}) (n : ℕ) :
    ((n : ℂ) + 1) * gasCoeff supp z (n + 1) =
      ∑ m ∈ range (n + 1), ((m : ℂ) + 1) * logCoeff supp z (m + 1) *
        gasCoeff supp z (n - m) := by
  have cancel (k : ℕ) (d : ℂ) : ((k : ℂ) + 1) * (d / ((k + 1).factorial : ℂ)) =
      d / (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
  change ((n : ℂ) + 1) * (gasRaw (V := Fin (n + 1)) supp z / ((n + 1).factorial : ℂ)) = _
  rw [cancel, gasRaw_root supp z expand, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl (fun m hm => ?_)
  unfold logCoeff gasCoeff
  rw [cancel]
  have hk : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
  have hchoose : (n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp [factorial_cast_ne_zero]
  rw [← hchoose]
  have hn : (n.choose m : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp [hn, factorial_cast_ne_zero]

private theorem gasCoeff_eq_card_sum (hne : ∀ p, (supp p).Nonempty) (n : ℕ) :
    gasCoeff supp z n = ∑ D ∈ (univ : Finset P).powersetCard n, gasWeight supp z D := by
  rw [gasCoeff, gasRaw_eq_card_sum supp z hne]
  exact mul_div_cancel_left₀ _ (factorial_cast_ne_zero n)

private theorem gasCoeff_hasSum (hne : ∀ p, (supp p).Nonempty) :
    HasSum (gasCoeff supp z) (∑' D, gasWeight supp z D) := by
  have hs : Summable (gasWeight supp z) :=
    summable_of_ne_finset_zero (s := univ) (fun D hD => (hD (mem_univ D)).elim)
  have hh := hs.hasSum.tsum_fiberwise (fun D : Finset P => D.card)
  convert hh using 1
  funext n
  rw [gasCoeff_eq_card_sum supp z hne, powersetCard_eq_filter, powerset_univ, sum_filter]
  change _ = ∑' D : {D : Finset P // D.card = n}, gasWeight supp z D
  symm
  refine (_root_.tsum_subtype {D : Finset P | D.card = n} (gasWeight supp z)).trans ?_
  rw [tsum_fintype]
  refine sum_congr rfl (fun D _ => ?_)
  by_cases h : D.card = n <;> simp [Set.indicator, h]

private theorem logCoeff_succ (n : ℕ) :
    logCoeff supp z (n + 1) =
      ∑ x : Fin (n + 1) → P, clusterWeight supp (fun c => ∏ i, z (c.2 i)) ⟨n, x⟩ := by
  rw [logCoeff, connectedRaw, div_eq_mul_inv, mul_comm, mul_sum]
  refine sum_congr (by ext x; simp) (fun x _ => ?_)
  rw [clusterWeight, factorialWeight, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact (mul_assoc _ _ _).symm

private theorem summable_norm_logCoeff
    (hw : Summable (fun c => ‖clusterWeight supp (fun d => ∏ i, z (d.2 i)) c‖)) :
    Summable (fun n => ‖logCoeff supp z n‖) := by
  rw [← summable_nat_add_iff 1]
  have h := hw.sigma
  simp only [tsum_fintype] at h
  exact h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    rw [logCoeff_succ]
    exact norm_sum_le _ _)

private theorem tsum_logCoeff
    (hw : Summable (fun c => ‖clusterWeight supp (fun d => ∏ i, z (d.2 i)) c‖)) :
    (∑' n, logCoeff supp z n) = ∑' c, clusterWeight supp (fun d => ∏ i, z (d.2 i)) c := by
  rw [(summable_norm_logCoeff supp z hw).of_norm.tsum_eq_zero_add, hw.of_norm.tsum_sigma]
  simp only [show logCoeff supp z 0 = 0 from rfl, zero_add, tsum_fintype, logCoeff_succ]

/-- On a finite label type, the compatible-set sum is the exponential of the tuple sum. -/
theorem tsum_eq_exp_finite (expand : UrsellGraphExpansion.Stmt.{0})
    (hne : ∀ p, (supp p).Nonempty)
    (hw : Summable (fun c => ‖clusterWeight supp (fun d => ∏ i, z (d.2 i)) c‖)) :
    (∑' D, gasWeight supp z D) = Complex.exp (∑' c,
      clusterWeight supp (fun d => ∏ i, z (d.2 i)) c) := by
  have hg0 : gasCoeff supp z 0 = 1 := by
    rw [gasCoeff_eq_card_sum supp z hne]
    simp [gasWeight, pairwiseDisjoint]
  have hg : Summable (fun n => ‖gasCoeff supp z n‖) := by
    refine summable_of_ne_finset_zero (s := range (Fintype.card P + 1)) (fun n hn => ?_)
    have hlt : Fintype.card P < n := by
      simp only [mem_range, not_lt] at hn
      omega
    rw [gasCoeff_eq_card_sum supp z hne, powersetCard_eq_empty.mpr (by simpa using hlt),
      sum_empty, norm_zero]
  have hrec (n : ℕ) : ((n : ℂ) + 1) * gasCoeff supp z (n + 1) =
      -∑ m ∈ range (n + 1), ((m : ℂ) + 1) * (-logCoeff supp z (m + 1)) *
        gasCoeff supp z (n - m) := by
    simpa only [mul_neg, neg_mul, sum_neg_distrib, neg_neg] using
      gasCoeff_recurrence supp z expand n
  have hh := tsum_eq_exp_of_recurrence (fun n => -logCoeff supp z n) (gasCoeff supp z)
    (by simp [logCoeff]) hg0 hrec (by simpa using summable_norm_logCoeff supp z hw) hg
  rwa [tsum_neg, neg_neg, (gasCoeff_hasSum supp z hne).tsum_eq, tsum_logCoeff supp z hw] at hh

end SigmaModel.Bg.Mayer
