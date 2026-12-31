module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Jets in chosen directions (for `HistoryWordCount`, P2:L2033–2036)

General facts on iterated derivatives read on directions of a given set, so that no constant
depends on the dimension of the domain: the product rule for a finite product of functions,
of which at most `m` are differentiated, and the composition with a map on `Z → V` which
moves a bounded number of coordinates and reads every other coordinate from itself.
-/

public section

open scoped Topology

namespace SigmaModel.HistoryWordCount

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {q : E} (D : Set E)

/-- The jets of `F` at `q` in directions of `D` are at most `α X ^ l`, for `l ≤ m`. -/
@[expose] def DirLe (q : E) (m : ℕ) (F : E → ℝ) (α X : ℝ) : Prop :=
  ∀ l ≤ m, ∀ w : Fin l → E, (∀ i, w i ∈ D) → ‖iteratedFDeriv ℝ l F q w‖ ≤ α * X ^ l

theorem dirLe_mul (hU : IsOpen U) (hq : q ∈ U) (m : ℕ) (F G : E → ℝ) (α β X Y : ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (bF : DirLe D q m F α X) (bG : DirLe D q m G β Y) :
    ∀ w : Fin m → E, (∀ i, w i ∈ D) →
      ‖iteratedFDeriv ℝ m (fun y => F y * G y) q w‖ ≤ α * β * (X + Y) ^ m := by
  induction m generalizing F G α β with
  | zero =>
    intro w hw
    have h1 := bF 0 le_rfl w hw
    have h2 := bG 0 le_rfl w hw
    simp only [iteratedFDeriv_zero_apply, pow_zero, mul_one] at h1 h2 ⊢
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) hα
  | succ m ih =>
    intro w hw
    set w0 := w (Fin.last m) with hw0
    have htop : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k =>
      WithTop.coe_le_coe.2 le_top
    have hmem : U ∈ 𝓝 q := hU.mem_nhds hq
    -- the derivative in the last direction
    have hd : ∀ H : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) H U →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ H y w0) U := fun H hH =>
      (hH.fderiv_of_isOpen hU (le_of_eq rfl)).clm_apply contDiffOn_const
    have hsucc : ∀ (H : E → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) H U → ∀ (l : ℕ) (u : Fin l → E),
        iteratedFDeriv ℝ l (fun y => fderiv ℝ H y w0) q u =
          iteratedFDeriv ℝ (l + 1) H q (Fin.snoc u w0) := by
      intro H hH l u
      have h1 : ContDiffAt ℝ l (fderiv ℝ H) q :=
        ((hH.fderiv_of_isOpen hU (le_of_eq rfl)).contDiffAt hmem).of_le (htop l)
      have h2 := (ContinuousLinearMap.apply ℝ ℝ w0).iteratedFDeriv_comp_left h1 le_rfl
      rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      exact congrArg (fun T => T u) h2
    have hb : ∀ (H : E → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) H U → ∀ γ Z : ℝ,
        DirLe D q (m + 1) H γ Z → DirLe D q m (fun y => fderiv ℝ H y w0) (γ * Z) Z := by
      intro H hH γ Z bH l hl u hu
      rw [hsucc H hH, mul_assoc, ← pow_succ']
      refine bH (l + 1) (by omega) _ fun i => ?_
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hw _
      | cast i => rw [Fin.snoc_castSucc]; exact hu i
    have hFm : DirLe D q m F α X := fun l hl => bF l (by omega)
    have hGm : DirLe D q m G β Y := fun l hl => bG l (by omega)
    have hinit : ∀ i, Fin.init w i ∈ D := fun i => hw _
    have h1 := ih (fun y => fderiv ℝ F y w0) G (α * X) β (hd F hF) hG (mul_nonneg hα hX) hβ
      (hb F hF α X bF) hGm (Fin.init w) hinit
    have h2 := ih F (fun y => fderiv ℝ G y w0) α (β * Y) hF (hd G hG) hα (mul_nonneg hβ hY)
      hFm (hb G hG β Y bG) (Fin.init w) hinit
    have heq : (fun y => fderiv ℝ (fun y => F y * G y) y w0) =ᶠ[𝓝 q]
        ((fun y => fderiv ℝ F y w0 * G y) + fun y => F y * fderiv ℝ G y w0) := by
      filter_upwards [hmem] with y hy
      have hFy : DifferentiableAt ℝ F y :=
        (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      have hGy : DifferentiableAt ℝ G y :=
        (hG.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      rw [fderiv_fun_mul hFy hGy]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    have hFG : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F y * G y) U := hF.mul hG
    have hsplit : iteratedFDeriv ℝ (m + 1) (fun y => F y * G y) q w =
        iteratedFDeriv ℝ m (fun y => fderiv ℝ F y w0 * G y) q (Fin.init w) +
          iteratedFDeriv ℝ m (fun y => F y * fderiv ℝ G y w0) q (Fin.init w) := by
      conv_lhs => rw [← Fin.snoc_init_self w]
      rw [← hw0, ← hsucc _ hFG, (heq.iteratedFDeriv ℝ m).eq_of_nhds,
        iteratedFDeriv_add_apply (((hd F hF).mul hG).contDiffAt hmem |>.of_le (htop m))
          ((hF.mul (hd G hG)).contDiffAt hmem |>.of_le (htop m))]
      rfl
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    ring

/-- A product of functions with a common growth rate: only the number of factors enters. -/
theorem dirLe_prod {ι : Type*} (hU : IsOpen U) (hq : q ∈ U) (m : ℕ) (s : Finset ι)
    (h : ι → E → ℝ) (α : ι → ℝ) {X : ℝ} (hX : 0 ≤ X)
    (hh : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (h i) U) (hα : ∀ i ∈ s, 0 ≤ α i)
    (b : ∀ i ∈ s, DirLe D q m (h i) (α i) X) :
    DirLe D q m (fun y => ∏ i ∈ s, h i y) (∏ i ∈ s, α i) (s.card * X) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro l _ w _
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul, one_mul]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · rw [iteratedFDeriv_const_of_ne hl.ne', zero_pow hl.ne']
      simp
  | insert a s ha ih =>
    intro l hl w hw
    have hs := fun i hi => hh i (Finset.mem_insert_of_mem hi)
    have hαs := fun i hi => hα i (Finset.mem_insert_of_mem hi)
    have hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∏ i ∈ s, h i y) U := contDiffOn_prod hs
    have h1 := ih hs hαs fun i hi => b i (Finset.mem_insert_of_mem hi)
    have h2 := dirLe_mul D hU hq l (h a) (fun y => ∏ i ∈ s, h i y) (α a) (∏ i ∈ s, α i) X
      (s.card * X) (hh a (Finset.mem_insert_self _ _)) hP (hα a (Finset.mem_insert_self _ _))
      (Finset.prod_nonneg hαs) hX (mul_nonneg (Nat.cast_nonneg _) hX)
      (fun k hk => b a (Finset.mem_insert_self _ _) k (hk.trans hl))
      (fun k hk => h1 k (hk.trans hl)) w hw
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine h2.trans_eq ?_
    push_cast
    ring

end Product

section Composition

variable {Z V : Type*} [Fintype Z] [DecidableEq Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The constant of the composition with a map which moves at most `N` coordinates. -/
@[expose] noncomputable def compConst (m N : ℕ) (B : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), ∑ c : OrderedFinpartition l, (((N : ℝ) + 1) * B) ^ c.length

theorem one_le_compConst (m N : ℕ) {B : ℝ} (hB : 0 ≤ B) : 1 ≤ compConst m N B := by
  have h0 : ∀ l, 0 ≤ ∑ c : OrderedFinpartition l, (((N : ℝ) + 1) * B) ^ c.length := fun l =>
    Finset.sum_nonneg fun _ _ => pow_nonneg (mul_nonneg (by positivity) hB) _
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => h0 l)
    (Finset.mem_range.2 (Nat.succ_pos m)))
  have hlen : (default : OrderedFinpartition 0).length = 0 :=
    Nat.le_zero.1 (default : OrderedFinpartition 0).length_le
  rw [Fintype.sum_unique, hlen, pow_zero]

omit [Fintype Z] in
/-- A multilinear map on sums of boundedly many coordinate vectors. -/
private theorem norm_apply_le_of_support {p N : ℕ} {B K : ℝ} (hB : 0 < B)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin p => Z → V) ℝ)
    (hf : ∀ (I : Fin p → Z) (v : Fin p → V), (∀ j, ‖v j‖ ≤ 1) →
      ‖f fun j => Pi.single (I j) (v j)‖ ≤ K)
    (y : Fin p → Z → V) (S : Fin p → Finset Z) (hS : ∀ j, (S j).card ≤ N + 1)
    (hsupp : ∀ j, ∀ z ∉ S j, y j z = 0) (hy : ∀ j z, ‖y j z‖ ≤ B) (hK : 0 ≤ K) :
    ‖f y‖ ≤ (((N : ℝ) + 1) * B) ^ p * K := by
  have hsum : y = fun j => ∑ z ∈ S j, Pi.single z (y j z) := by
    funext j z
    rw [Finset.sum_apply, Finset.sum_pi_single]
    split_ifs with h
    · rfl
    · exact hsupp j z h
  have h1 : f y = ∑ r ∈ Fintype.piFinset S, f fun j => Pi.single (r j) (y j (r j)) := by
    conv_lhs => rw [hsum]
    exact f.toMultilinearMap.map_sum_finset (fun j z => Pi.single z (y j z)) S
  have h2 : ∀ r : Fin p → Z, ‖f fun j => Pi.single (r j) (y j (r j))‖ ≤ B ^ p * K := by
    intro r
    have e : (fun j => (Pi.single (r j) (y j (r j)) : Z → V)) =
        fun j => B • Pi.single (r j) (B⁻¹ • y j (r j)) := by
      funext j
      rw [← Pi.single_smul, smul_inv_smul₀ hB.ne']
    rw [e, f.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
      norm_pow, Real.norm_of_nonneg hB.le]
    refine mul_le_mul_of_nonneg_left (hf r _ fun j => ?_) (pow_nonneg hB.le _)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hB.le, inv_mul_le_iff₀ hB, mul_one]
    exact hy j (r j)
  have hcard : ((Fintype.piFinset S).card : ℝ) ≤ ((N : ℝ) + 1) ^ p := by
    have h : (Fintype.piFinset S).card ≤ (N + 1) ^ p := by
      rw [Fintype.card_piFinset]
      refine (Finset.prod_le_pow_card _ _ (N + 1) fun j _ => hS j).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast h
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => h2 r).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg hB.le _) hK)

/-- Faà di Bruno in coordinate directions: the constant depends on the number of moved
coordinates and the jets of the map, not on the number of coordinates. -/
theorem norm_jet_comp_le {m N : ℕ} {B K : ℝ} (hB : 0 < B) (F : (Z → V) → ℝ)
    (Φ : (Z → V) → Z → V) (q : Z → V) (hF : ContDiffAt ℝ m F (Φ q))
    (hΦ : ContDiffAt ℝ m Φ q) (M : Finset Z) (hM : M.card ≤ N)
    (hsupp : ∀ s, 1 ≤ s → s ≤ m → ∀ (I : Fin s → Z) (v : Fin s → V), ∀ z ∉ M,
      (∃ j, I j ≠ z) → iteratedFDeriv ℝ s Φ q (fun j => Pi.single (I j) (v j)) z = 0)
    (hbound : ∀ s, 1 ≤ s → s ≤ m → ∀ (I : Fin s → Z) (v : Fin s → V), (∀ j, ‖v j‖ ≤ 1) →
      ∀ z, ‖iteratedFDeriv ℝ s Φ q (fun j => Pi.single (I j) (v j)) z‖ ≤ B)
    (hFb : ∀ l ≤ m, ∀ (I : Fin l → Z) (v : Fin l → V), (∀ j, ‖v j‖ ≤ 1) →
      ‖iteratedFDeriv ℝ l F (Φ q) (fun j => Pi.single (I j) (v j))‖ ≤ K)
    {l : ℕ} (hl : l ≤ m) (I : Fin l → Z) (v : Fin l → V) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖iteratedFDeriv ℝ l (F ∘ Φ) q (fun j => Pi.single (I j) (v j))‖ ≤
      compConst m N B * K := by
  have hK : 0 ≤ K :=
    (norm_nonneg _).trans (hFb 0 (Nat.zero_le _) Fin.elim0 Fin.elim0 fun j => j.elim0)
  have hterm : ∀ c : OrderedFinpartition l,
      ‖(ftaylorSeries ℝ F (Φ q)).compAlongOrderedFinpartition (ftaylorSeries ℝ Φ q) c
        (fun j => Pi.single (I j) (v j))‖ ≤ (((N : ℝ) + 1) * B) ^ c.length * K := by
    intro c
    rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
    refine norm_apply_le_of_support hB (iteratedFDeriv ℝ c.length F (Φ q))
      (fun J u hu => hFb _ (c.length_le.trans hl) J u hu) _
      (fun j => insert (I (c.emb j ⟨0, c.partSize_pos j⟩)) M)
      (fun j => (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hM))
      (fun j z hz => ?_) (fun j z => ?_) hK
    · rw [Finset.mem_insert, not_or] at hz
      exact hsupp (c.partSize j) (c.partSize_pos j) ((c.partSize_le j).trans hl) _ _ z hz.2
        ⟨⟨0, c.partSize_pos j⟩, Ne.symm hz.1⟩
    · exact hbound (c.partSize j) (c.partSize_pos j) ((c.partSize_le j).trans hl) _ _
        (fun i => hv _) z
  have h0 : ∀ k, 0 ≤ ∑ c : OrderedFinpartition k, (((N : ℝ) + 1) * B) ^ c.length := fun k =>
    Finset.sum_nonneg fun _ _ => pow_nonneg (mul_nonneg (by positivity) hB.le) _
  have hsum : ∑ c : OrderedFinpartition l, (((N : ℝ) + 1) * B) ^ c.length ≤ compConst m N B :=
    Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  rw [iteratedFDeriv_comp hF hΦ (by exact_mod_cast hl), FormalMultilinearSeries.taylorComp,
    _root_.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hsum hK

end Composition

end SigmaModel.HistoryWordCount
