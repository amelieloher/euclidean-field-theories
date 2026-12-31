module

public import SigmaModel.Proofs.Euclid.Parameters.CoordinateJets

/-! # Smoothness and polynomial growth of mixed jets (P2:L2635). -/

public section

open Set Filter

namespace SigmaModel.EuclidParameters

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {U : Set (κ → ℝ)} {F : (κ → ℝ) → EuclidCoords ι d → ℝ}

/-- Every mixed partial is smooth on the joint open parameter domain. -/
theorem mixed_smooth (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ))
    (J : List (κ ⊕ EuclidCoord ι d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (euclidMixed F J)) (U ×ˢ univ) := by
  induction J with
  | nil => exact hF
  | cons a J ih =>
    let v : (κ → ℝ) × EuclidCoords ι d :=
      a.elim (fun k => (Pi.single k 1, 0)) (fun c => (0, Pi.single c 1))
    have hOpen : IsOpen (U ×ˢ (univ : Set (EuclidCoords ι d))) := hU.prod isOpen_univ
    apply ((ih.fderiv_of_isOpen hOpen (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply
      (contDiffOn_const (c := v))).congr
    rintro ⟨t, z⟩ ht
    have hd := (ih.contDiffAt (hOpen.mem_nhds ht)).differentiableAt (by simp)
    cases a with
    | inl k =>
      have hl : HasFDerivAt (fun u : κ → ℝ => (u, z))
          ((ContinuousLinearMap.id ℝ (κ → ℝ)).prod 0) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const z t)
      have hc := hd.hasFDerivAt.comp t hl
      change HasFDerivAt (fun u => euclidMixed F J u z) _ t at hc
      simp [euclidMixed, Bg.coordDeriv, hc.fderiv, v]
    | inr c =>
      have hl : HasFDerivAt (fun u : EuclidCoords ι d => (t, u))
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ _)) z :=
        (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
      have hc := hd.hasFDerivAt.comp z hl
      change HasFDerivAt (euclidMixed F J t) _ z at hc
      simp [euclidMixed, Bg.coordDeriv, hc.fderiv, v]

/-- Restrict a jointly smooth mixed derivative to a parameter slice. -/
theorem mixed_smooth_slice (h : EuclidParamTest U F) {t : κ → ℝ} (ht : t ∈ U)
    (J : List (κ ⊕ EuclidCoord ι d)) :
    ContDiff ℝ (⊤ : ℕ∞) (euclidMixed F J t) := by
  have hs := (mixed_smooth h.1 h.2.1 J).comp
    ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn (s := univ)
    (fun z _ => ⟨ht, mem_univ z⟩)
  exact contDiffOn_univ.mp hs

theorem mixed_smooth_param (h : EuclidParamTest U F) (z : EuclidCoords ι d)
    (J : List (κ ⊕ EuclidCoord ι d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => euclidMixed F J t z) U :=
  (mixed_smooth h.1 h.2.1 J).comp
    (contDiff_id.prodMk (contDiff_const (c := z))).contDiffOn
    (fun _t ht => ⟨ht, mem_univ z⟩)

/-- Pure parameter derivatives prepended to any mixed jet. -/
theorem partial_mixed_param (D : List κ) (J : List (κ ⊕ EuclidCoord ι d))
    (t : κ → ℝ) (z : EuclidCoords ι d) :
    euclidParamPartial (fun u => euclidMixed F J u z) D t =
      euclidMixed F (D.map Sum.inl ++ J) t z := by
  induction D generalizing t with
  | nil => rfl
  | cons k D ih =>
    simp only [euclidParamPartial, List.map_cons, List.cons_append, euclidMixed]
    rw [show euclidParamPartial (fun u => euclidMixed F J u z) D =
      fun u => euclidMixed F (D.map Sum.inl ++ J) u z from funext ih]

/-- Pure spatial derivatives prepended to any mixed jet. -/
theorem partial_mixed_space (C : List (EuclidCoord ι d))
    (J : List (κ ⊕ EuclidCoord ι d)) (t : κ → ℝ) (z : EuclidCoords ι d) :
    euclidParamPartial (euclidMixed F J t) C z =
      euclidMixed F (C.map Sum.inr ++ J) t z := by
  induction C generalizing z with
  | nil => rfl
  | cons c C ih =>
    simp only [euclidParamPartial, List.map_cons, List.cons_append, euclidMixed]
    rw [show euclidParamPartial (euclidMixed F J t) C =
      euclidMixed F (C.map Sum.inr ++ J) t from funext ih]

end SigmaModel.EuclidParameters

namespace SigmaModel

open EuclidParameters

theorem EuclidFamilyJets.proof : EuclidFamilyJets.Stmt := by
  intro ι κ _ _ _ _ d U F hF t ht D C
  let J := D.map Sum.inl ++ C.map Sum.inr
  change Bg.HasPolynomialJets (euclidMixed F J t)
  have hs := mixed_smooth_slice hF ht J
  refine ⟨hs, fun r => ?_⟩
  obtain ⟨ε, hε, hball, hbound⟩ := hF.2.2 t ht
  have h := fun a : Fin r → EuclidCoord ι d =>
    hbound ((List.ofFn a).map Sum.inr ++ J)
  choose A k hA hAk using h
  let B := ∑ a, A a
  let K := ∑ a, k a
  have hB : 0 ≤ B := Finset.sum_nonneg fun a _ => hA a
  refine ⟨(Fintype.card (Fin r → EuclidCoord ι d) : ℝ) * B, K,
    by positivity, fun z => ?_⟩
  rw [mul_assoc]
  apply norm_le_coordinate_bound _ (by positivity)
  intro a
  rw [← partial_eq_iterated isOpen_univ (hs.contDiffOn.of_le (by simp)) r le_rfl
    a z (mem_univ z), partial_mixed_space, Real.norm_eq_abs]
  refine (hAk a t (Metric.mem_ball_self hε) z).trans (mul_le_mul ?_ ?_ (by positivity) ?_)
  · exact Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ a)
  · exact pow_le_pow_right₀ (by linarith [norm_nonneg z])
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  · exact hB

end SigmaModel

