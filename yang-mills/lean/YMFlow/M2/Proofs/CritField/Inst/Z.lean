module

public import YMFlow.M2.Proofs.CritField.Lat.Flat
public import YMFlow.Paper.Defs.S11
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Proofs.CritField.Lat.Fix
public import YMFlow.M1.Defs.Torus
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Critical.Critical09
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Torus.Torus06

/-!
# The instance `ℤ⁴`
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritField

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁}

variable {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h}

theorem rdF_single_Z (x : Pt ℤ) (S : Finset (Link ℤ)) (e : (Lib.Critical.LZ K).Fr) (X : Lie N) :
    (Lib.Critical.LZ K).rdF (S := S) ((Lib.Critical.LZ K).rdW x) (lp.single ∞ e X) =
      fun g => if g.1 = (e.1.1 - x, e.1.2) then X else 0 := by
  funext g
  rw [Lib.Critical.Lat.rdF_apply]
  have hiff : (Lib.Critical.LZ K).rdW x g.1 = e.1 ↔ g.1 = (e.1.1 - x, e.1.2) := by
    constructor
    · intro h'
      rw [← h']
      exact Prod.ext (add_sub_cancel_right _ _).symm rfl
    · intro h'
      rw [h']
      exact Prod.ext (sub_add_cancel _ _) rfl
  by_cases ht : (Lib.Critical.LZ K).tree ((Lib.Critical.LZ K).rdW x g.1)
  · rw [Lib.Critical.Lat.extF_tree _ _ ht, if_neg fun h' => e.2 (by rw [← hiff.2 h']; exact ht)]
  · rw [(Lib.Critical.LZ K).extF_free _ ⟨_, ht⟩]
    by_cases h' : (Lib.Critical.LZ K).rdW x g.1 = e.1
    · have : (⟨(Lib.Critical.LZ K).rdW x g.1, ht⟩ : (Lib.Critical.LZ K).Fr) = e := Subtype.ext h'
      rw [this, lp.single_apply_self, if_pos (hiff.1 h')]
    · rw [lp.single_apply_ne (E := fun _ : (Lib.Critical.LZ K).Fr => Lie N) ∞ e X fun h2 => h' (congrArg Subtype.val h2),
        if_neg fun h3 => h' (hiff.2 h3)]

/-- The second derivative of a term of the action. -/
theorem D2_inl_Z (p : Pt ℤ × Finset (Link ℤ)) (e e' : (Lib.Critical.LZ K).Fr) (X Y : Lie N) :
    (Lib.Critical.latFam K W0.toLocalTerms D.KJ D.CQ (Lib.Critical.LZ K)).D2 (.inl p) 0 (Lib.Critical.ιe ((Lib.Critical.LZ K).YP N) e' Y) (Lib.Critical.ιe ((Lib.Critical.LZ K).YP N) e X) =
      derivForm (fun U => W0.a p.2 (translate p.1 U)) (shiftLinks p.1 p.2) 2 ![e'.1, e.1] ![Y, X] := by
  obtain ⟨x, S⟩ := p
  rw [Lib.Critical.D2_jA (.inl (x, S)) ((Lib.Critical.LZ K).rdF (S := S) ((Lib.Critical.LZ K).rdW x)) (Lib.Critical.W_three S) (Lib.Critical.tau_inl_jA (x, S)),
    Lib.Torus.derivForm_shift (W0.a S) S (W0.dep S) (W0.smooth S) x, Lib.Taylor.derivForm_apply, rdF_single_Z, rdF_single_Z]
  show derivX (W0.a S) S 1 2 _ = _
  split_ifs with hS
  · congr 1
    funext i g
    match i with
    | 0 =>
      show (if g.1 = (e'.1.1 - x, e'.1.2) then Y else 0) =
        (Pi.single (⟨(e'.1.1 - x, e'.1.2), hS 0⟩ : S) Y : S → Lie N) g
      rw [Pi.single_apply]
      exact if_congr ⟨fun h1 => Subtype.ext h1, fun h1 => congrArg Subtype.val h1⟩ rfl rfl
    | 1 =>
      show (if g.1 = (e.1.1 - x, e.1.2) then X else 0) =
        (Pi.single (⟨(e.1.1 - x, e.1.2), hS 1⟩ : S) X : S → Lie N) g
      rw [Pi.single_apply]
      exact if_congr ⟨fun h1 => Subtype.ext h1, fun h1 => congrArg Subtype.val h1⟩ rfl rfl
  · obtain ⟨i, hi⟩ := not_forall.1 hS
    refine ContinuousMultilinearMap.map_coord_zero _ i ?_
    funext g
    match i, hi with
    | 0, hi =>
      have hi' : ((e'.1.1 - x, e'.1.2) : Link ℤ) ∉ S := hi
      exact if_neg fun hg => hi' (by rw [← hg]; exact g.2)
    | 1, hi =>
      have hi' : ((e.1.1 - x, e.1.2) : Link ℤ) ∉ S := hi
      exact if_neg fun hg => hi' (by rw [← hg]; exact g.2)

theorem action_hess_Z {Kf : Kern} (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kf e e' * inner ℝ X Y) (hsy : Kf.IsSymm)
    (e e' : (Lib.Critical.LZ K).Fr) (X Y : Lie N) :
    ∑' p, (Lib.Critical.latFam K W0.toLocalTerms D.KJ D.CQ (Lib.Critical.LZ K)).D2 (.inl p) 0 (Lib.Critical.ιe ((Lib.Critical.LZ K).YP N) e' Y) (Lib.Critical.ιe ((Lib.Critical.LZ K).YP N) e X) =
      Kf e.1 e'.1 * inner ℝ Y X := by
  simp only [D2_inl_Z]
  rw [← Lib.OneStep.coverForm_apply one_le_two (Lib.OneStep.coverForm_summable W0.toLocalTerms _), Lib.OneStep.coverForm_eq_hessian', hK, hsy]

theorem QT_Z (f : Link ℤ) (e : (Lib.Critical.LZ K).Fr) : QT K (Lib.Critical.LZ K) f e = K.params.TbKern f e.1 := by
  have h1 : (fun g => if (Lib.Critical.LZ K).rdQ f g = e.1 then (1 : ℝ) else 0) =
      translate (coarseZ K.b f.1) (Pi.single e.1 (1 : ℝ) : Field ℤ ℝ) := by
    funext g
    unfold translate
    rw [Pi.single_apply]
    rfl
  unfold QT
  rw [h1, Lib.Misc.TbarM_translate]
  rfl

/-! ## The lower bound of `M` -/

theorem l2sq_finsupp (A : Link ℤ →₀ ℝ) : Memℓ2 ⇑A ∧ l2sq ⇑A = ∑ e ∈ A.support, A e ^ 2 := by
  have h0 : ∀ e ∉ A.support, A e ^ 2 = 0 := fun e he => by rw [Finsupp.notMem_support_iff.1 he]; simp
  exact ⟨summable_of_ne_finset_zero h0, tsum_eq_sum h0⟩

/-- `M ≥ 1/C` from `⟨g,Γg⟩ ≤ C|g|²` and the Legendre formula for `⟨g,Γg⟩`. -/
theorem Mker_lower {p : BlockParams} {Kf : Kern} {cf C : ℝ} (hcf : 0 < cf) (hC : 0 < C)
    (hV : Fluctuation.Variational p Kf)
    (hB : ∀ g, FreeL2 p.b g → cf * l2sq g ≤ (Kf.gamma p).pair g g ∧ (Kf.gamma p).pair g g ≤ C * l2sq g)
    (A : Link ℤ →₀ ℝ) (hA : ∀ e, inTree p.b e → A e = 0) :
    C⁻¹ * ∑ e ∈ A.support, A e ^ 2 ≤ (Mker p Kf).quad A := by
  obtain ⟨-, -, hg, hsq, -⟩ := hV
  obtain ⟨hm, hl⟩ := l2sq_finsupp A
  rw [← hl, ← Kern.pair_eq_quad]
  have hz : Memℓ2 (0 : Field ℤ ℝ) := by
    show Summable fun e => (0 : Field ℤ ℝ) e ^ 2
    simp
  have hact : ∀ Kg : Kern, Kg.act (0 : Field ℤ ℝ) = 0 := fun Kg => by
    funext e
    show ∑' f, Kg e f • (0 : Field ℤ ℝ) f = 0
    simp
  have h1 := hsq (⇑A) 0 ⟨hm, hA⟩ hz
  have h2 : (Kf.prime p).pair 0 0 = 0 := by
    show ∑' e, (0 : Field ℤ ℝ) e * _ = 0
    simp
  have h3 : l2sq (0 - p.Tb ⇑A) = l2sq (p.Tb ⇑A) := by
    unfold l2sq
    exact tsum_congr fun e => by simp
  rw [hact, sub_zero, h2, add_zero, h3] at h1
  rw [← h1]
  by_cases hA0 : l2sq ⇑A = 0
  · rw [hA0, mul_zero]
    have h4 := (hB ⇑A ⟨hm, hA⟩)
    have hAz : ⇑A = 0 := by
      have h5 : ∀ e, A e ^ 2 = 0 := fun e =>
        le_antisymm (by rw [← hA0]; exact hm.le_tsum e fun _ _ => sq_nonneg _) (sq_nonneg _)
      funext e
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (h5 e)
    have h6 : Kf.pair ⇑A ⇑A = 0 := by
      rw [hAz]
      show ∑' e, (0 : Field ℤ ℝ) e * _ = 0
      simp
    rw [h6, zero_add]
    exact tsum_nonneg fun _ => sq_nonneg _
  · have hApos : 0 < l2sq ⇑A := lt_of_le_of_ne (tsum_nonneg fun _ => sq_nonneg _) (Ne.symm hA0)
    set g : Field ℤ ℝ := fun e => C⁻¹ * A e
    have hgs : l2sq g = C⁻¹ ^ 2 * l2sq ⇑A := by
      unfold l2sq
      rw [← tsum_mul_left]
      exact tsum_congr fun e => by simp only [g]; ring
    have hgm : Memℓ2 g := (hm.mul_left (C⁻¹ ^ 2)).congr fun e => by simp only [g]; ring
    have hgf : FreeL2 p.b g := ⟨hgm, fun e he => by simp only [g]; rw [hA e he, mul_zero]⟩
    have hgi : l2inner g ⇑A = C⁻¹ * l2sq ⇑A := by
      unfold l2inner l2sq
      rw [← tsum_mul_left]
      exact tsum_congr fun e => by simp only [g]; ring
    obtain ⟨b1, b2⟩ := hB g hgf
    rw [← hg g hgm] at b1 b2
    have hbdd : BddAbove (Set.range fun A' : {A' : Field ℤ ℝ // FreeL2 p.b A'} =>
        2 * l2inner g A'.1 - (Kf.pair A'.1 A'.1 + l2sq (p.Tb A'.1))) := by
      by_contra hn
      have h5 : gammaSup p Kf g = 0 := Real.iSup_of_not_bddAbove hn
      rw [h5, hgs] at b1
      have : 0 < cf * (C⁻¹ ^ 2 * l2sq ⇑A) := by positivity
      linarith
    have h6 : 2 * l2inner g ⇑A - (Kf.pair ⇑A ⇑A + l2sq (p.Tb ⇑A)) ≤ gammaSup p Kf g :=
      le_ciSup hbdd ⟨⇑A, hm, hA⟩
    have h7 : C * (C⁻¹ ^ 2 * l2sq ⇑A) = C⁻¹ * l2sq ⇑A := by field_simp
    rw [hgs, h7] at b2
    rw [hgi] at h6
    linarith

/-- **The flat data on `ℤ⁴`.** -/
theorem flat_Z {Kf : Kern} (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kf e e' * inner ℝ X Y) (hsy : Kf.IsSymm)
    {cf Cf : ℝ} (hcf : 0 < cf) (hF : Fluctuation.PartI K.params cf Cf Kf) :
    FlatData K W0.toLocalTerms D (Lib.Critical.LZ K) cf (max Cf 1) (max Cf 1)⁻¹
      (fun e e' => Mker K.params Kf e.1 e'.1) (fun e e' => Kf.gamma K.params e.1 e'.1) := by
  obtain ⟨⟨i0, i1, i2⟩, hV, hB, hG, -⟩ := hF
  have hC : 0 < max Cf 1 := lt_max_of_lt_right one_pos
  have hsub : ∀ (f : Link ℤ → ℝ), (∀ e, inTree K.b e → f e = 0) → ∑' e : (Lib.Critical.LZ K).Fr, f e.1 = ∑' e, f e :=
    fun f hf => tsum_subtype_eq_of_support_subset (s := {g | ¬ inTree K.b g}) fun e he ht => he (hf e ht)
  refine ⟨Lib.Critical.gradAt_zero, fun e e' X Y => ?_, fun e e' => ?_, fun e e'' => ?_, fun e e'' => ?_, fun s x => ?_⟩
  · rw [hk_zero (k := fun e e' => Kf e.1 e'.1) (action_hess_Z hK hsy)]
    simp only [QT_Z]
    rfl
  · exact (hG e.1 e'.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [hsub (fun e' => Kf.gamma K.params e.1 e' * Mker K.params Kf e' e''.1)
      fun e' he' => by rw [i0 _ _ (Or.inr he'), zero_mul], i2 _ _ e.2 e''.2]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  · rw [hsub (fun e' => Mker K.params Kf e.1 e' * Kf.gamma K.params e' e''.1)
      fun e' he' => by rw [i0 _ _ (Or.inl he'), mul_zero], i1 _ _ e.2 e''.2]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  · classical
    let A : Link ℤ →₀ ℝ := ∑ e ∈ s, Finsupp.single e.1 (x e)
    have hAv : ∀ e : (Lib.Critical.LZ K).Fr, A e.1 = if e ∈ s then x e else 0 := fun e => by
      simp only [A, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [← Finset.sum_ite_eq' s e x]
      exact Finset.sum_congr rfl fun e' _ => if_congr Subtype.ext_iff.symm rfl rfl
    have hAt : ∀ g, inTree K.b g → A g = 0 := fun g hg => by
      simp only [A, Finsupp.finsetSum_apply, Finsupp.single_apply]
      exact Finset.sum_eq_zero fun e' _ => if_neg fun h' => e'.2 (by rw [h']; exact hg)
    have hsupp : A.support ⊆ s.map ⟨Subtype.val, Subtype.val_injective⟩ := fun g hg => by
      have h1 : A g ≠ 0 := Finsupp.mem_support_iff.1 hg
      have h2 : ¬ inTree K.b g := fun ht => h1 (hAt g ht)
      have h3 := hAv ⟨g, h2⟩
      refine Finset.mem_map.2 ⟨⟨g, h2⟩, by_contra fun hn => h1 ?_, rfl⟩
      rw [if_neg hn] at h3
      exact h3
    have hsum : ∀ f : Link ℤ → ℝ, (∀ g, A g = 0 → f g = 0) → ∑ g ∈ A.support, f g = ∑ e ∈ s, f e.1 := fun f hf => by
      rw [Finset.sum_subset hsupp fun g _ hg => hf g (Finsupp.notMem_support_iff.1 hg), Finset.sum_map]
      rfl
    have h1 := Mker_lower hcf hC hV (fun g hg => ⟨(hB g hg).1, (hB g hg).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (tsum_nonneg fun _ => sq_nonneg _))⟩) A hAt
    unfold Kern.quad at h1
    rw [hsum (fun g => A g ^ 2) (fun g hg => by simp [hg]),
      Finset.sum_congr rfl fun g _ => hsum (fun g' => A g * Mker K.params Kf g g' * A g')
        (fun g' hg => by simp [hg]), hsum (fun g => ∑ e' ∈ s, A g * Mker K.params Kf g e'.1 * A e'.1)
        (fun g hg => by simp [hg])] at h1
    have hx : ∀ e ∈ s, A e.1 = x e := fun e he => by rw [hAv, if_pos he]
    have hMs : ∀ e e', Mker K.params Kf e e' = Mker K.params Kf e' e := fun e e' => by
      unfold Mker
      rw [hsy e e']
      congr 1
      exact tsum_congr fun f => mul_comm _ _
    calc (max Cf 1)⁻¹ * ∑ e ∈ s, x e ^ 2 = (max Cf 1)⁻¹ * ∑ e ∈ s, A e.1 ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun e he => by rw [hx e he]
      _ ≤ _ := h1
      _ = _ := Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun e' he' => by
          rw [hx e he, hx e' he', hMs e'.1 e.1]; ring

end YMFlow.M2.Proofs.CritField
