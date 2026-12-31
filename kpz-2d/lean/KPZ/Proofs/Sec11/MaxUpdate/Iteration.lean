module

import KPZ.Proofs.Common.LimitMeasurability
public import KPZ.Statements.Sec11.AssemblySupport

/-! # Iteration of an invariant max update on the product with an independent initial height -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

namespace KPZ.Foundations

private def unitSlice (L : Landscape) (s : ℝ) : KernelSlice :=
  kernelSlice L ⟨(s, s + 1), by linarith⟩

private theorem measurable_unitSlice (s : ℝ) : Measurable (fun L => unitSlice L s) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => ContinuousMap.measurable_eval _

private def iterateUpdate (U : KernelSlice × Height → Height) :
    (n : ℕ) → ((Fin n → KernelSlice) × Height) → Height
  | 0, z => z.2
  | n + 1, z =>
      U (z.1 (Fin.last n), iterateUpdate U n (fun i => z.1 i.castSucc, z.2))

private theorem measurable_iterateUpdate {U : KernelSlice × Height → Height}
    (hU : Measurable U) (n : ℕ) : Measurable (iterateUpdate U n) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    exact hU.comp (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk
      (ih.comp ((measurable_pi_iff.2 fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk measurable_snd)))

private theorem centeredMaxUpdate_comp
    (L : Landscape) (s u t : ℝ) (hsu : s < u) (hut : u < t)
    (hc : HasMaxCompositionAt L s u t hsu hut) (f g h : Height)
    (hf : IsCenteredMaxUpdate (kernelSlice L ⟨(s, u), hsu⟩) f g)
    (hg : IsCenteredMaxUpdate (kernelSlice L ⟨(u, t), hut⟩) g h) :
    IsCenteredMaxUpdate (kernelSlice L ⟨(s, t), hsu.trans hut⟩) f h := by
  obtain ⟨_, a, ha⟩ := hf
  obtain ⟨h0, b, hb⟩ := hg
  refine ⟨h0, a + b, fun y => ?_⟩
  have hupper (x : Plane) :
      f x + landscapeValue L s t (hsu.trans hut) x y ≤ h y + (a + b) := by
    obtain ⟨z, hz⟩ := (hc x y).2
    have h₁ := (ha z).1 x
    have h₂ := (hb y).1 z
    change f x + landscapeValue L s u hsu x z ≤ g z + a at h₁
    change g z + landscapeValue L u t hut z y ≤ h y + b at h₂
    linarith
  refine ⟨hupper, ?_⟩
  obtain ⟨z, hz⟩ := (hb y).2
  obtain ⟨x, hx⟩ := (ha z).2
  refine ⟨x, le_antisymm (hupper x) ?_⟩
  change f x + landscapeValue L s u hsu x z = g z + a at hx
  change g z + landscapeValue L u t hut z y = h y + b at hz
  have hcomp := (hc x y).1 z
  change h y + (a + b) ≤ f x + landscapeValue L s t (hsu.trans hut) x y
  linarith

private theorem map_pair_with_independent_input
    {Ω A B F H : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace F] [MeasurableSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure F) [IsProbabilityMeasure μ]
    {a : Ω → A} {b : Ω → B} (ha : Measurable a) (hb : Measurable b)
    (hi : IndepFun a b P) {g : B × F → H} (hg : Measurable g) :
    (P.prod μ).map (fun z => (a z.1, g (b z.1, z.2))) =
      (P.map a).prod ((P.prod μ).map (fun z => g (b z.1, z.2))) := by
  let ab := fun ω => (a ω, b ω)
  let assoc : (A × B) × F ≃ᵐ A × (B × F) := MeasurableEquiv.prodAssoc
  have hmab : Measurable ab := ha.prodMk hb
  have hm₁ : Measurable (Prod.map ab (id : F → F)) := hmab.prodMap measurable_id
  have hm₂ : Measurable (Prod.map (id : A → A) g) := measurable_id.prodMap hg
  have hm₃ : Measurable (Prod.map b (id : F → F)) := hb.prodMap measurable_id
  calc
    _ = (((P.prod μ).map (Prod.map ab id)).map assoc).map (Prod.map id g) := by
      rw [Measure.map_map assoc.measurable hm₁,
        Measure.map_map hm₂ (assoc.measurable.comp hm₁)]
      rfl
    _ = ((P.map a).prod ((P.map b).prod μ)).map (Prod.map id g) := by
      rw [← Measure.map_prod_map P μ hmab measurable_id, Measure.map_id,
        hi.map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable, Measure.prodAssoc_prod]
    _ = _ := by
      have hprod : (P.map b).prod μ = (P.prod μ).map (Prod.map b id) := by
        simpa using Measure.map_prod_map P μ hb (measurable_id (α := F))
      rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, hprod, Measure.map_map hg hm₃]
      rfl

/-- Under the max composition and independent stationary interval laws, the normalized update
from an integer time in the past preserves any invariant law. This is the iteration used in the
deduction of Theorem C, on an explicit product with the invariant initial law. -/
public theorem invariantMaxUpdateIteration : InvariantMaxUpdateIteration.Stmt := by
  intro Ω _ P _ Z hmZ hcomp hind hshift admissible μ hμ
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨U, hU, hUval, hUlaw⟩ := hμ.2.2
  have hunit (s : ℝ) :
      P.map (fun ω => unitSlice (Z ω).1 s) = limitUnitLaw P Z := by
    let eval := fun z : Landscape × LimitHeight => unitSlice z.1 0
    have heval : Measurable eval := (measurable_unitSlice 0).comp measurable_fst
    have hOne : Measurable (fun ω => translateLimit s 0 (Z ω)) :=
      (KPZ.measurable_translateLimit s 0).comp hmZ
    have h := congrArg (Measure.map eval) (hshift s 0)
    rw [Measure.map_map heval hOne, Measure.map_map heval hmZ] at h
    convert h using 2
    · funext ω
      ext x
      simp [unitSlice, eval, translateLimit, kernelSlice, add_comm]
    · simp [limitUnitLaw, eval, unitSlice, kernelSlice, Function.comp_def]
  have hcomp' : ∀ᵐ z : Ω × Height ∂P.prod μ,
      ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t),
        HasMaxCompositionAt (Z z.1).1 s u t hsu hut := by
    exact ae_of_ae_map (p := fun ω => ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t),
      HasMaxCompositionAt (Z ω).1 s u t hsu hut) measurable_fst.aemeasurable (by simpa using hcomp)
  intro n hn
  let s : ℝ := -(n : ℝ)
  let past := fun j (ω : Ω) (i : Fin j) => unitSlice (Z ω).1 (s + i.1)
  let output := fun j (z : Ω × Height) => iterateUpdate U j (past j z.1, z.2)
  have mpast (j : ℕ) : Measurable (past j) :=
    measurable_pi_iff.2 fun i => (measurable_unitSlice (s + i.1)).comp hmZ.fst
  have mout (j : ℕ) : Measurable (output j) :=
    (measurable_iterateUpdate hU j).comp (((mpast j).comp measurable_fst).prodMk measurable_snd)
  have step (j : ℕ) :
      (P.prod μ).map (fun z => (unitSlice (Z z.1).1 (s + j), output j z)) =
        (limitUnitLaw P Z).prod ((P.prod μ).map (output j)) := by
    let fresh := fun ω => unitSlice (Z ω).1 (s + j)
    let I : Fin 2 → Set ℝ := ![Icc (s + j) (s + j + 1), Icc s (s + j)]
    have hOrd (i : Fin 2) : OrdConnected (I i) := by
      fin_cases i <;> exact ordConnected_Icc
    have hDis : Pairwise (fun i k => Disjoint (interior (I i)) (interior (I k))) := by
      intro i k hik
      fin_cases i <;> fin_cases k <;> try exact (hik rfl).elim
      · change Disjoint (interior (Icc (s + j) (s + j + 1))) (interior (Icc s (s + j)))
        rw [interior_Icc, interior_Icc]
        exact disjoint_left.2 fun _ h₁ h₂ => (not_lt_of_ge h₂.2.le) h₁.1
      · change Disjoint (interior (Icc s (s + j))) (interior (Icc (s + j) (s + j + 1)))
        rw [interior_Icc, interior_Icc]
        exact disjoint_left.2 fun _ h₁ h₂ => (not_lt_of_ge h₁.2.le) h₂.1
    have hind' := (hind 2 I hOrd hDis).indep (by decide : (0 : Fin 2) ≠ 1)
    have hIF : IndepFun fresh (past j) P := by
      refine indep_of_indep_of_le hind' ?_ ?_
      · exact le_iSup_of_le
          ⟨⟨(s + j, s + j + 1), by linarith⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
          le_rfl
      · have hm : @Measurable Ω (Fin j → KernelSlice)
            (landscapeSigma (fun ω => (Z ω).1) (I 1)) inferInstance (past j) := by
          let _ : MeasurableSpace Ω := landscapeSigma (fun ω => (Z ω).1) (I 1)
          apply measurable_pi_iff.2
          intro i
          apply measurable_iff_comap_le.2
          have hi : s + (i : ℕ) + 1 ≤ s + j := by
            have hd : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast i.isLt
            linarith
          exact le_iSup_of_le
            ⟨⟨(s + (i : ℕ), s + (i : ℕ) + 1), by linarith⟩,
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)], by linarith⟩,
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)], hi⟩⟩ le_rfl
        exact measurable_iff_comap_le.1 hm
    have h := map_pair_with_independent_input P μ
      ((measurable_unitSlice (s + j)).comp hmZ.fst) (mpast j) hIF
      (measurable_iterateUpdate hU j)
    change _ = (P.map fresh).prod _ at h
    rw [show P.map fresh = limitUnitLaw P Z from hunit (s + j)] at h
    exact h
  have heq (j : ℕ) (z : Ω × Height) :
      output (j + 1) z = U (unitSlice (Z z.1).1 (s + j), output j z) := by
    rfl
  have all (j : ℕ) : (P.prod μ).map (output j) = μ ∧
      ∀ᵐ z ∂P.prod μ, ∀ hst : s < s + j,
        IsCenteredMaxUpdate (kernelSlice (Z z.1).1 ⟨(s, s + j), hst⟩) z.2 (output j z) := by
    induction j with
    | zero =>
      refine ⟨by simp [output, iterateUpdate], .of_forall fun z hst => ?_⟩
      simp at hst
    | succ j ih =>
      let pair := fun z : Ω × Height => (unitSlice (Z z.1).1 (s + j), output j z)
      have hmPair : Measurable pair :=
        (((measurable_unitSlice (s + j)).comp hmZ.fst).comp measurable_fst).prodMk (mout j)
      have hPair : (P.prod μ).map pair = (limitUnitLaw P Z).prod μ := (step j).trans (by rw [ih.1])
      have hval : ∀ᵐ z ∂P.prod μ,
          IsCenteredMaxUpdate (pair z).1 (pair z).2 (U (pair z)) := by
        apply ae_of_ae_map (p := fun v => IsCenteredMaxUpdate v.1 v.2 (U v)) hmPair.aemeasurable
        rw [hPair]
        exact hUval
      refine ⟨?_, ?_⟩
      · change (P.prod μ).map (U ∘ pair) = μ
        rw [← Measure.map_map hU hmPair, hPair, hUlaw]
      · filter_upwards [hcomp', ih.2, hval] with z hcompz hprev hnext
        intro hst
        rw [heq]
        change IsCenteredMaxUpdate (kernelSlice (Z z.1).1 ⟨(s, s + (j + 1 : ℕ)), hst⟩)
          z.2 (U (pair z))
        by_cases hj : j = 0
        · subst j
          simpa [pair, unitSlice, output, iterateUpdate] using hnext
        · have hs : s < s + j := by
            exact lt_add_of_pos_right _ (by exact_mod_cast Nat.pos_of_ne_zero hj)
          have hu : s + (j : ℝ) < s + (j : ℝ) + 1 := by linarith
          have h := centeredMaxUpdate_comp (Z z.1).1 s (s + j) (s + j + 1) hs hu
            (hcompz _ _ _ hs hu) z.2 (output j z) (U (pair z)) (hprev hs) hnext
          simpa only [Nat.cast_succ, ← add_assoc] using h
  refine ⟨output n, mout n, (all n).1, ?_⟩
  filter_upwards [(all n).2] with z hz
  have hst : s < s + n := lt_add_of_pos_right _ hn
  simpa [s] using hz hst

end KPZ.Foundations
