module

public import YMFlow.M1.Proofs.Fluctuation.TbRows
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# `M = K + T̄*T̄` on the free links: Schur bounds and finite coercivity (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- The free links (not in the tree). -/
def Free (b : ℕ) : Set (Link ℤ) := {e | ¬ inTree b e}

/-- The restriction of a kernel to a set of links. -/
def restr (I : Set (Link ℤ)) (X : Kern) : I → I → ℝ := fun i j => X i j

theorem rowB_restr (I : Set (Link ℤ)) {X : Kern} {S : ℝ} (h : Lib.Misc.RowB X S) : Lib.Misc.RowB (restr I X) S :=
  fun i => ⟨(h i).1.subtype I,
    (Summable.tsum_subtype_le (fun e => |X i e|) I (fun _ => abs_nonneg _) (h i).1).trans (h i).2⟩

theorem RowB.add {β γ : Type} {X Y : β → γ → ℝ} {S S' : ℝ} (hX : Lib.Misc.RowB X S) (hY : Lib.Misc.RowB Y S') :
    Lib.Misc.RowB (X + Y) (S + S') := fun i => by
  have hs : Summable fun j => |X i j| + |Y i j| := (hX i).1.add (hY i).1
  have hle : ∀ j, |(X + Y) i j| ≤ |X i j| + |Y i j| := fun j => abs_add_le _ _
  have h1 : Summable fun j => |(X + Y) i j| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hs
  refine ⟨h1, ?_⟩
  calc ∑' j, |(X + Y) i j| ≤ ∑' j, (|X i j| + |Y i j|) := Summable.tsum_le_tsum hle h1 hs
    _ = ∑' j, |X i j| + ∑' j, |Y i j| := Summable.tsum_add (hX i).1 (hY i).1
    _ ≤ S + S' := add_le_add (hX i).2 (hY i).2

/-- The Schur bound of `M` (rows). -/
theorem M_row (p : BlockParams) (hb : 1 ≤ p.b) {K : Kern} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hK : K.wnorm ν ≤ ENNReal.ofReal C) : Lib.Misc.RowB (Mker p K) (C + SttB p) := by
  rw [Mker_eq]; exact (YMFlow.M1.Fluctuation.RowB.add (Lib.Misc.rowB_of_wnorm hν hC hK)) (ttk_row p hb)

/-- The Schur bound of `M` (columns). -/
theorem M_col (p : BlockParams) (hb : 1 ≤ p.b) {K : Kern} {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hK : K.wnorm ν ≤ ENNReal.ofReal C) : Lib.Misc.RowB (Lib.Misc.ktr (Mker p K)) (C + SttB p) := by
  rw [Mker_eq]; exact (YMFlow.M1.Fluctuation.RowB.add (Lib.Misc.colB_of_wnorm hν hC hK)) (ttk_col p hb)

theorem M_symm (p : BlockParams) {K : Kern} (hK : K.IsSymm) (e e' : Link ℤ) :
    Mker p K e e' = Mker p K e' e := by
  rw [Mker_eq]; simp only [Pi.add_apply]; rw [hK e e', ttk_symm]

theorem summable_TbKern_mul (p : BlockParams) (hb : 1 ≤ p.b) (i j : Link ℤ) :
    Summable fun f => p.TbKern f i * p.TbKern f j := by
  have hs := ((TbKern_col p hb j).1).mul_left (Lib.Resolvent.Ct p)
  refine (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun f => ?_) hs).of_abs
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (Lib.Resolvent.abs_TbKern_le p f i) (abs_nonneg _)

/-- Coercivity of `M` on the finitely supported free fields, with constant `η / C0`. -/
theorem M_fin_coercive (p : BlockParams) (hg : TbGrad p) (hcyc : Cycles.For ℝ) (hb : 1 ≤ p.b) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (η : ℝ) (K : Kern), 0 < η → η ≤ 1 →
      (∀ A : Link ℤ →₀ ℝ, η * curlSq A ≤ K.quad A) → ∀ (s : Finset (Free p.b)) (a : Free p.b → ℝ),
        η / C0 * ∑ i ∈ s, a i ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * restr (Free p.b) (Mker p K) i j * a j := by
  classical
  obtain ⟨C0, hC0, hco⟩ := coercive_fin p hg hcyc hb
  refine ⟨C0, hC0, fun η K hη hη1 hK s a => ?_⟩
  set A : Link ℤ →₀ ℝ := ∑ i ∈ s, Finsupp.single (i : Link ℤ) (a i) with hAdef
  set S : Finset (Link ℤ) := s.map (Function.Embedding.subtype _)
  have hA : ∀ e, A e = ∑ i ∈ s, if (i : Link ℤ) = e then a i else 0 := fun e => by
    rw [hAdef, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply
  have hAi : ∀ i : Free p.b, A i = if i ∈ s then a i else 0 := fun i => by
    rw [hA]
    simp only [Subtype.coe_inj]
    exact Finset.sum_ite_eq' s i a
  have hA0 : ∀ e, e ∉ S → A e = 0 := fun e he => by
    rw [hA]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg]
    rintro rfl
    exact he (Finset.mem_map_of_mem _ hi)
  have hsupp : A.support ⊆ S := fun e he => by
    by_contra h
    exact (Finsupp.mem_support_iff.1 he) (hA0 e h)
  have hsum : ∀ F : Link ℤ → ℝ, (∀ e, A e = 0 → F e = 0) →
      ∑ e ∈ A.support, F e = ∑ i ∈ s, F i := fun F hF => by
    rw [Finset.sum_subset hsupp fun e _ he => hF e (Finsupp.notMem_support_iff.1 he)]
    exact Finset.sum_map _ _ _
  have hfree : ∀ e, inTree p.b e → A e = 0 := fun e he => by
    by_cases hS : e ∈ S
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hS
      exact absurd he i.2
    · exact hA0 e hS
  -- the three sums
  have h1 : ∑ e ∈ A.support, A e ^ 2 = ∑ i ∈ s, a i ^ 2 := by
    rw [hsum _ fun e h => by rw [h]; ring]
    exact Finset.sum_congr rfl fun i hi => by rw [hAi, if_pos hi]
  have hQ : K.quad A = ∑ i ∈ s, ∑ j ∈ s, a i * K i j * a j := by
    unfold Kern.quad
    rw [hsum _ fun e h => Finset.sum_eq_zero fun e' _ => by rw [h]; ring]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hsum _ fun e h => by rw [h]; ring]
    exact Finset.sum_congr rfl fun j hj => by rw [hAi, hAi, if_pos hi, if_pos hj]
  have hTb : ∀ f, p.Tb A f = ∑ i ∈ s, p.TbKern f i * a i := fun f => by
    rw [Lib.Resolvent.Tb_eq_tsum, tsum_eq_sum (s := A.support) fun e he => by
      rw [Finsupp.notMem_support_iff.1 he, mul_zero]]
    rw [hsum _ fun e h => by rw [h, mul_zero]]
    exact Finset.sum_congr rfl fun i hi => by rw [hAi, if_pos hi]
  have hTb2 : ∀ f, p.Tb A f ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, a i * (p.TbKern f i * p.TbKern f j) * a j := fun f => by
    rw [hTb, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsi : ∀ i j : Free p.b, Summable fun f => a i * (p.TbKern f i * p.TbKern f j) * a j :=
    fun i j => ((summable_TbKern_mul p hb i j).mul_left (a i)).mul_right (a j)
  have hsT : Summable fun f => p.Tb A f ^ 2 := by
    simp only [hTb2]
    exact summable_sum fun i _ => summable_sum fun j _ => hsi i j
  have hT : ∑' f, p.Tb A f ^ 2 = ∑ i ∈ s, ∑ j ∈ s, a i * ttk p i j * a j := by
    simp only [hTb2]
    rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => hsi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_right, tsum_mul_left]; rfl
  have hle : ∑ f ∈ A.support.image (clink p.b), p.Tb A f ^ 2 ≤ ∑' f, p.Tb A f ^ 2 :=
    Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) hsT
  have hcurl : η * curlSq A ≤ K.quad A := hK A
  have hc := hco A hfree
  have hT0 : 0 ≤ ∑' f, p.Tb A f ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hcs : curlSq A ≤ η⁻¹ * K.quad A := by
    rw [le_inv_mul_iff₀ hη]; exact hcurl
  have hinv : 1 ≤ η⁻¹ := one_le_inv₀ hη |>.2 hη1
  have key : ∑ i ∈ s, a i ^ 2 ≤ C0 * η⁻¹ * (K.quad A + ∑' f, p.Tb A f ^ 2) := by
    rw [← h1]
    refine hc.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    nlinarith
  have hM : ∑ i ∈ s, ∑ j ∈ s, a i * restr (Free p.b) (Mker p K) i j * a j =
      K.quad A + ∑' f, p.Tb A f ^ 2 := by
    rw [hQ, hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [restr, Mker_eq, Pi.add_apply]; ring
  rw [hM, div_mul_eq_mul_div, div_le_iff₀ hC0]
  have := mul_le_mul_of_nonneg_left key hη.le
  calc η * ∑ i ∈ s, a i ^ 2 ≤ η * (C0 * η⁻¹ * (K.quad A + ∑' f, p.Tb A f ^ 2)) := this
    _ = (K.quad A + ∑' f, p.Tb A f ^ 2) * C0 := by field_simp

end YMFlow.M1.Fluctuation
