module

public import SigmaModel.Statements.Bg.Complex.L1Families
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Weighted coefficient families

Finite products, evaluation, substitution, sums, multiplication, and contraction
for the coefficient algebra at L1899–L1962, L1970–L1986, and L3472–L3487.
L1929–L1943 uses sums of families, and L1947 uses contraction in Gaussian pairings.



-/

public section

open scoped BigOperators

namespace SigmaModel.Bg

private theorem hasSum_product_of_norm {X Y K : Type*} [NormedField K] [CompleteSpace K]
    (f : X → K) (g : Y → K) (s : K) (hf : Summable fun x => ‖f x‖)
    (hg : HasSum g s) (hg' : Summable fun y => ‖g y‖) :
    (Summable fun x : X × Y => ‖f x.1 * g x.2‖) ∧
      HasSum (fun x : X × Y => f x.1 * g x.2) ((∑' x, f x) * s) := by
  have h : Summable fun x : X × Y => ‖f x.1 * g x.2‖ := Summable.mul_norm hf hg'
  exact ⟨h, HasSum.mul hf.of_norm.hasSum hg h.of_norm⟩

private theorem hasSum_fin_product {J K : Type*} [NormedField K] [CompleteSpace K]
    (p : ℕ) (f : Fin p → J → K) (hf : ∀ k, Summable fun j => ‖f k j‖) :
    (Summable fun z : Fin p → J => ‖∏ k, f k (z k)‖) ∧
      HasSum (fun z : Fin p → J => ∏ k, f k (z k)) (∏ k, ∑' j, f k j) := by
  induction p with
  | zero => exact ⟨(hasSum_unique _).summable, by simp⟩
  | succ p ih =>
    obtain ⟨ht, hs⟩ := ih (fun k => f k.succ) fun k => hf k.succ
    let e : (Fin (p + 1) → J) ≃ J × (Fin p → J) := (Fin.consEquiv fun _ => J).symm
    have he (z : Fin (p + 1) → J) :
        ∏ k, f k (z k) = f 0 (e z).1 * ∏ k, f k.succ ((e z).2 k) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hmul (g : (Fin p → J) → K) (s : K)
        (hg : HasSum g s) (hg' : Summable fun z => ‖g z‖) :
        (Summable fun x : J × (Fin p → J) => ‖f 0 x.1 * g x.2‖) ∧
          HasSum (fun x : J × (Fin p → J) => f 0 x.1 * g x.2) ((∑' j, f 0 j) * s) :=
      hasSum_product_of_norm (f 0) g s (hf 0) hg hg'
    obtain ⟨hnorm, hsum⟩ := hmul _ _ hs ht
    constructor
    · exact (e.summable_iff.mpr hnorm).congr fun z => congrArg norm (he z).symm
    · rw [Fin.prod_univ_succ]
      simpa only [Function.comp_def, ← he] using e.hasSum_iff.mpr hsum

theorem FamilyProductSum.proof : FamilyProductSum.Stmt := by
  intro κ J K _ _ _ f hf
  let e := Fintype.equivFin κ
  obtain ⟨h1, h2⟩ :=
    hasSum_fin_product (Fintype.card κ) (fun k => f (e.symm k)) fun k => hf _
  let E : (κ → J) ≃ (Fin (Fintype.card κ) → J) := e.arrowCongr (Equiv.refl J)
  have hE (b : κ → J) : ∏ k, f (e.symm k) (E b k) = ∏ j, f j (b j) := by
    rw [← e.symm.prod_comp fun j => f j (b j)]
    rfl
  constructor
  · exact (E.summable_iff.mpr h1).congr fun b => congrArg norm (hE b)
  · have h := E.hasSum_iff.mpr h2
    rw [← e.symm.prod_comp fun j => ∑' z, f j z]
    simpa only [Function.comp_def, hE] using h

private theorem norm_familyTerm_le {κ I K : Type*} [Fintype κ] [NormedField K]
    {w : κ → I → ℝ} (c : (κ → I) → K) {φ : κ → I → K}
    (hφ : ∀ j x, ‖φ j x‖ ≤ w j x) (a : κ → I) :
    ‖familyTerm c φ a‖ ≤ familyMajorant w c a := by
  rw [familyTerm, familyMajorant, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun j _ => norm_nonneg (φ j (a j))) fun j _ => hφ j (a j))
    (norm_nonneg _)

theorem FamilyEval.proof : FamilyEval.Stmt := by
  intro κ I K _ _ _ w c φ hc hφ
  exact ⟨hc.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_familyTerm_le c hφ),
    tsum_of_norm_bounded hc.hasSum (norm_familyTerm_le c hφ)⟩

theorem FamilySubst.proof : FamilySubst.Stmt := by
  intro κ I J K _ _ _ w v A c M _ hv _ hc hM
  have hv0 j z := (hv j z).le
  let P (a : κ → I) (b : κ → J) := ‖c a‖ * ∏ j, (‖M j (a j) (b j)‖ * v j (b j))
  have hP0 (a : κ → I) (b : κ → J) : 0 ≤ P a b :=
    mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hv0 _ _))
  have hr (a : κ → I) :
      Summable (P a) ∧ ∑' b, P a b ≤ (∏ j, A j) * familyMajorant w c a := by
    have h := (FamilyProductSum.proof (fun j z => ‖M j (a j) z‖ * v j z) fun j => by
      refine (hM j (a j)).1.congr fun z => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hv0 _ _))]).2
    refine ⟨h.summable.mul_left _, ?_⟩
    change ∑' b, ‖c a‖ * _ ≤ _
    rw [tsum_mul_left, h.tsum_eq]
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun j _ => tsum_nonneg fun z => mul_nonneg (norm_nonneg _) (hv0 j z))
      fun j _ => (hM j (a j)).2) (norm_nonneg _)).trans_eq ?_
    rw [Finset.prod_mul_distrib, familyMajorant]
    ring
  have hs : Summable (fun x : (κ → I) × (κ → J) => P x.1 x.2) :=
    (summable_prod_of_nonneg fun x => hP0 x.1 x.2).2 ⟨fun a => (hr a).1,
      Summable.of_nonneg_of_le (fun a => tsum_nonneg (hP0 a))
        (fun a => (hr a).2) (hc.mul_left _)⟩
  have hPe (a : κ → I) (b : κ → J) :
      P a b = ‖c a * ∏ j, M j (a j) (b j)‖ * ∏ j, v j (b j) := by
    change ‖c a‖ * _ = _
    rw [Finset.prod_mul_distrib, norm_mul, norm_prod, mul_assoc]
  have hVpos (b : κ → J) : 0 < ∏ j, v j (b j) := Finset.prod_pos fun j _ => hv _ _
  have h1 (b : κ → J) : Summable (fun a => ‖c a * ∏ j, M j (a j) (b j)‖) :=
    (summable_mul_right_iff (hVpos b).ne').mp
      ((hs.prod_symm.prod_factor b).congr fun a => hPe a b)
  have hz (b : κ → J) : familyMajorant v (familySubst M c) b ≤ ∑' a, P a b := by
    simp only [hPe]
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (h1 b)) (hVpos b).le
  have hb : Summable fun b => ∑' a, P a b := hs.prod_symm.prod
  have h2 : Summable (familyMajorant v (familySubst M c)) :=
    Summable.of_nonneg_of_le (fun b => mul_nonneg (norm_nonneg _) (hVpos b).le) hz hb
  refine ⟨h1, h2, ?_, fun ψ hψ => ?_⟩
  · calc
      familyNorm v (familySubst M c) ≤ ∑' b, ∑' a, P a b := h2.tsum_le_tsum hz hb
      _ = ∑' a, ∑' b, P a b := Summable.tsum_comm (f := P) hs
      _ ≤ ∑' a, (∏ j, A j) * familyMajorant w c a :=
        hs.prod.tsum_le_tsum (fun a => (hr a).2) (hc.mul_left _)
      _ = _ := tsum_mul_left
  have hMψ (j : κ) (x : I) (z : J) : ‖M j x z * ψ j z‖ ≤ ‖M j x z‖ * v j z := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hψ j z) (norm_nonneg _)
  have g1 (j : κ) (x : I) : Summable (fun z => ‖M j x z * ψ j z‖) :=
    (hM j x).1.of_nonneg_of_le (fun _ => norm_nonneg _) (hMψ j x)
  have g2 (j : κ) (x : I) : ‖∑' z, M j x z * ψ j z‖ ≤ A j * w j x :=
    (tsum_of_norm_bounded (hM j x).1.hasSum (hMψ j x)).trans (hM j x).2
  let F (a : κ → I) (b : κ → J) := c a * ∏ j, (M j (a j) (b j) * ψ j (b j))
  have g3 : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded hs fun x => ?_
    change ‖F x.1 x.2‖ ≤ P x.1 x.2
    dsimp only [F]
    rw [norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hMψ j _ _)
      (norm_nonneg _)
  refine ⟨g1, g2, ?_, (FamilyEval.proof v _ ψ h2 hψ).1, ?_⟩
  · have hscaled : Summable (familyMajorant (fun j x => A j * w j x) c) := by
      refine (hc.mul_left (∏ j, A j)).congr fun a => ?_
      rw [familyMajorant, familyMajorant, Finset.prod_mul_distrib]
      ring
    exact (FamilyEval.proof _ c _ hscaled g2).1
  · symm
    calc
      ∑' a, familyTerm c (fun j x => ∑' z, M j x z * ψ j z) a
          = ∑' a, ∑' b, F a b := by
            refine tsum_congr fun a => ?_
            have h := (FamilyProductSum.proof
              (fun j z => M j (a j) z * ψ j z) fun j => g1 j (a j)).2
            simp only [F, tsum_mul_left, h.tsum_eq, familyTerm]
      _ = ∑' b, ∑' a, F a b := (Summable.tsum_comm g3).symm
      _ = ∑' b, familyTerm (familySubst M c) ψ b := by
        refine tsum_congr fun b => ?_
        rw [familyTerm, familySubst, ← tsum_mul_right]
        exact tsum_congr fun a => by
          dsimp only [F]
          rw [Finset.prod_mul_distrib, mul_assoc]

theorem FamilyTsum.proof : FamilyTsum.Stmt := by
  intro κ I K η _ _ _ w c hw hc hn
  have hW (a : κ → I) : 0 ≤ ∏ j, w j (a j) := Finset.prod_nonneg fun j _ => hw _ _
  have h0 (i : η) (a : κ → I) : 0 ≤ familyMajorant w (c i) a :=
    mul_nonneg (norm_nonneg _) (hW a)
  have hs : Summable (fun x : η × (κ → I) => familyMajorant w (c x.1) x.2) :=
    (summable_prod_of_nonneg fun x => h0 x.1 x.2).2 ⟨hc, hn⟩
  have h1 (a : κ → I) (ha : ∏ j, w j (a j) ≠ 0) : Summable fun i => ‖c i a‖ :=
    (summable_mul_right_iff ha).mp (hs.prod_symm.prod_factor a)
  have hz (a : κ → I) :
      familyMajorant w (fun a => ∑' i, c i a) a ≤ ∑' i, familyMajorant w (c i) a := by
    by_cases ha : ∏ j, w j (a j) = 0
    · rw [familyMajorant, ha, mul_zero]
      exact tsum_nonneg fun i => h0 i a
    · simp only [familyMajorant]
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (h1 a ha)) (hW a)
  have hb : Summable fun a => ∑' i, familyMajorant w (c i) a := hs.prod_symm.prod
  have h2 : Summable (familyMajorant w fun a => ∑' i, c i a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (norm_nonneg _) (hW a)) hz hb
  refine ⟨fun a ha => h1 a (Finset.prod_pos fun j _ => ha j).ne', h2, ?_, fun φ hφ => ?_⟩
  · refine (h2.tsum_le_tsum hz hb).trans_eq ?_
    exact Summable.tsum_comm (f := fun i a => familyMajorant w (c i) a) hs
  have h3 : Summable (fun x : η × (κ → I) => familyTerm (c x.1) φ x.2) :=
    Summable.of_norm_bounded hs fun x => norm_familyTerm_le (c x.1) hφ x.2
  refine ⟨hn.of_nonneg_of_le (fun _ => norm_nonneg _) fun i =>
    tsum_of_norm_bounded (hc i).hasSum (norm_familyTerm_le (c i) hφ), ?_⟩
  rw [← Summable.tsum_comm (f := fun i a => familyTerm (c i) φ a) h3]
  refine tsum_congr fun a => ?_
  simp only [familyTerm]
  rw [tsum_mul_right]

theorem FamilySum.proof : FamilySum.Stmt := by
  intro κ I K η _ _ _ S w c d hw hc
  have hm (i : η) (a : κ → I) :
      familyMajorant w (fun a => d i * c i a) a = ‖d i‖ * familyMajorant w (c i) a := by
    rw [familyMajorant, familyMajorant, norm_mul, mul_assoc]
  have h := FamilyTsum.proof w (fun (i : S) a => d i * c i a) hw
    (fun i => ((hc i i.2).mul_left ‖d i‖).congr fun a => (hm i a).symm)
    (hasSum_fintype _).summable
  have hC : (fun a => ∑' i : S, d i * c i a) = fun a => ∑ i ∈ S, d i * c i a := by
    funext a
    rw [tsum_fintype]
    exact Finset.sum_coe_sort S fun i => d i * c i a
  have hN (i : η) : familyNorm w (fun a => d i * c i a) = ‖d i‖ * familyNorm w (c i) := by
    rw [familyNorm, familyNorm, tsum_congr (hm i), tsum_mul_left]
  simp only [hC, hN] at h
  obtain ⟨-, h2, h3, h4⟩ := h
  refine ⟨h2, h3.trans_eq ?_, fun φ hφ => (h4 φ hφ).2.trans ?_⟩
  · rw [tsum_fintype]
    exact Finset.sum_coe_sort S fun i => ‖d i‖ * familyNorm w (c i)
  · rw [tsum_fintype, Finset.sum_coe_sort S fun i => ∑' a,
      familyTerm (fun a => d i * c i a) φ a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun a => by
      simp only [familyTerm]
      rw [mul_assoc]

theorem FamilyMul.proof : FamilyMul.Stmt := by
  intro κ τ I K _ _ _ _ w v c d hc hd
  let e : (κ ⊕ τ → I) ≃ (κ → I) × (τ → I) := Equiv.sumArrowEquivProdArrow κ τ I
  let C (a : κ ⊕ τ → I) := c (a ∘ Sum.inl) * d (a ∘ Sum.inr)
  have hmaj (a : κ ⊕ τ → I) :
      familyMajorant (Sum.elim w v) C a =
        familyMajorant w c (e a).1 * familyMajorant v d (e a).2 := by
    simp only [familyMajorant, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, C, norm_mul]
    change _ = (‖c (a ∘ Sum.inl)‖ * ∏ j, w j (a (Sum.inl j))) *
      (‖d (a ∘ Sum.inr)‖ * ∏ j, v j (a (Sum.inr j)))
    ring
  have hcn : Summable (fun a => ‖familyMajorant w c a‖) := by
    simpa only [Real.norm_eq_abs] using hc.abs
  have hdn : Summable (fun b => ‖familyMajorant v d b‖) := by
    simpa only [Real.norm_eq_abs] using hd.abs
  have h := hasSum_product_of_norm (familyMajorant w c) (familyMajorant v d)
    (familyNorm v d) hcn hd.hasSum hdn
  refine ⟨?_, ?_, fun φ ψ hφ hψ => ?_⟩
  · exact (e.summable_iff.mpr h.2.summable).congr fun a => (hmaj a).symm
  · unfold familyNorm at *
    rw [tsum_congr hmaj, e.tsum_eq (fun x => familyMajorant w c x.1 * familyMajorant v d x.2)]
    exact h.2.tsum_eq
  · have hterm (a : κ ⊕ τ → I) :
        familyTerm C (Sum.elim φ ψ) a = familyTerm c φ (e a).1 * familyTerm d ψ (e a).2 := by
      simp only [familyTerm, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      change _ = (c (a ∘ Sum.inl) * ∏ j, φ j (a (Sum.inl j))) *
        (d (a ∘ Sum.inr) * ∏ j, ψ j (a (Sum.inr j)))
      ring
    have g1 := (FamilyEval.proof w c φ hc hφ).1
    have g2 := (FamilyEval.proof v d ψ hd hψ).1
    have g := hasSum_product_of_norm (familyTerm c φ) (familyTerm d ψ) _
      g1 g2.of_norm.hasSum g2
    rw [tsum_congr hterm, e.tsum_eq (fun x => familyTerm c φ x.1 * familyTerm d ψ x.2)]
    exact g.2.tsum_eq

theorem FamilyContract.proof : FamilyContract.Stmt := by
  intro κ τ I K _ _ _ _ w v c g B hw hg hc
  let e : (τ → I) × (κ → I) ≃ (κ ⊕ τ → I) :=
    (Equiv.prodComm _ _).trans (Equiv.sumArrowEquivProdArrow κ τ I).symm
  let d (b : τ → I) (a : κ → I) := c (Sum.elim a b) * g b
  have he (b : τ → I) (a : κ → I) :
      familyMajorant (Sum.elim w v) c (e (b, a)) =
        ‖c (Sum.elim a b)‖ * ((∏ j, w j (a j)) * ∏ j, v j (b j)) := by
    rw [familyMajorant, Fintype.prod_sum_type]
    rfl
  have hle (x : (τ → I) × (κ → I)) :
      familyMajorant w (d x.1) x.2 ≤ B * familyMajorant (Sum.elim w v) c (e x) := by
    rcases x with ⟨b, a⟩
    rw [he, familyMajorant]
    dsimp only [d]
    rw [norm_mul]
    calc
      ‖c (Sum.elim a b)‖ * ‖g b‖ * (∏ j, w j (a j)) =
          (‖c (Sum.elim a b)‖ * ∏ j, w j (a j)) * ‖g b‖ := by ring
      _ ≤ (‖c (Sum.elim a b)‖ * ∏ j, w j (a j)) * (B * ∏ j, v j (b j)) :=
        mul_le_mul_of_nonneg_left (hg b)
          (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ => hw j (a j)))
      _ = _ := by ring
  have hs0 : Summable fun x => B * familyMajorant (Sum.elim w v) c (e x) :=
    (e.summable_iff.mpr hc).mul_left B
  have hs : Summable fun x : (τ → I) × (κ → I) => familyMajorant w (d x.1) x.2 :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun j _ => hw j (x.2 j))) hle hs0
  obtain ⟨-, hsum, hbound, heval⟩ := FamilyTsum.proof w d hw hs.prod_factor hs.prod
  refine ⟨hsum, hbound.trans ?_, fun φ hφ => ?_⟩
  · calc
      ∑' b, familyNorm w (d b) =
          ∑' x : (τ → I) × (κ → I), familyMajorant w (d x.1) x.2 := hs.tsum_prod.symm
      _ ≤ ∑' x, B * familyMajorant (Sum.elim w v) c (e x) := hs.tsum_le_tsum hle hs0
      _ = _ := by
        rw [tsum_mul_left, e.tsum_eq (familyMajorant (Sum.elim w v) c)]
        rfl
  · change (∑' a, familyTerm (fun a => ∑' b, d b a) φ a) = _
    rw [(heval φ hφ).2]
    refine tsum_congr fun b => ?_
    rw [← tsum_mul_right]
    exact tsum_congr fun a => by
      simp only [familyTerm, d]
      rw [mul_right_comm]


end SigmaModel.Bg
