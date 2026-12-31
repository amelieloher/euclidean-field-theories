module

public import SigmaModel.Proofs.Obs.EdgeLift.Average
public import SigmaModel.Proofs.Obs.EdgeLift.Inverse
public import SigmaModel.Proofs.Obs.EdgeLift.PositiveSymbol
public import SigmaModel.Proofs.Obs.EdgeLift.Realization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The preliminary edge lift
`EdgeLift.proof` proves the statement for L790–L794, L869–L871,
L6699–L6704 and L6793–L6797. The curl term is proportional to the weighted
form distance from the Laplacian. Lattice Combes–Thomas gives the inverse
after the symmetry average.
-/

public section

namespace SigmaModel

open Bg ObsEdgeLift

private structure CoeffLiftData (β : EdgeCoef) (κ : Lattice → ℝ) (c : ℝ) : Prop where
  form : formOfEdge β = κ
  mass : EdgeMass β
  lower : EdgeLower β c

private theorem CoeffLiftData.rotate {β κ c F}
    (h : CoeffLiftData β κ c) (hκ : IsForm F κ) : CoeffLiftData (rotate β) κ c :=
  ⟨funext fun z => by rw [form_rotate, h.form, hκ.turn], mass_rotate h.mass, lower_rotate h.lower⟩

private theorem CoeffLiftData.adjoint {β κ c F}
    (h : CoeffLiftData β κ c) (hκ : IsForm F κ) : CoeffLiftData (adjoint β) κ c :=
  ⟨funext fun z => by rw [form_adjoint, h.form, form_even hκ], mass_adjoint h.mass,
    lower_adjoint h.lower⟩

private theorem CoeffLiftData.swap {β κ c} (h : CoeffLiftData β κ c) :
    CoeffLiftData β.swap (fun z => κ (swapAxes z)) c :=
  ⟨funext fun z => by rw [form_swap, h.form], mass_swap h.mass, lower_swap h.lower⟩

private theorem CoeffLiftData.mean {A B κ c} (hA : CoeffLiftData A κ c) (hB : CoeffLiftData B κ c) :
    CoeffLiftData (mean A B) κ c := by
  refine ⟨funext fun z => ?_, mass_mean hA.mass hB.mass, lower_mean hA.lower hB.lower⟩
  rw [form_mean, hA.form, hB.form]
  ring

private noncomputable def average (β : EdgeCoef) : EdgeCoef :=
  selfAdjointAverage (rotateAverage β)

private theorem average_data {β κ c F} (h : CoeffLiftData β κ c) (hκ : IsForm F κ) :
    CoeffLiftData (average β) κ c := by
  have h₁ := h.rotate hκ
  have h₂ := h₁.rotate hκ
  have h₃ := h₂.rotate hκ
  have hg : CoeffLiftData (rotateAverage β) κ c := by
    rw [rotate_as_mean]
    exact (h.mean h₁).mean (h₂.mean h₃)
  rw [average, selfAdjoint_as_mean]
  exact hg.mean (hg.adjoint hκ)

private theorem average_turn (β : EdgeCoef) : rotate (average β) = average β :=
  average_turn_of_turn (turn_average_fixed β)

private theorem average_adj (β : EdgeCoef) : adjoint (average β) = average β :=
  average_symm (rotateAverage β)

private theorem average_identity : average (edgeScalar 1) = edgeScalar 1 := by
  simp [average, selfAdjoint_as_mean, rotate_as_mean, identity_rotate, identity_adjoint, mean_self]

private theorem average_zero : average 0 = 0 := by
  ext z i j
  simp [average, selfAdjointAverage, rotateAverage, rotate, adjoint]

private noncomputable def averageFactor (a : ℝ) : ℝ :=
  let R := 4 * Real.exp (a * 2)
  (1 + R + R ^ 2 + R ^ 3) / 4

private theorem averageFactor_pos (a : ℝ) : 0 < averageFactor a := by
  unfold averageFactor
  positivity

private theorem average_dist {a t : ℝ} {β β' : EdgeCoef} (ha : 0 ≤ a)
    (h : β.DistLe β' a t) : (average β).DistLe (average β') a (averageFactor a * t) := by
  let R := 4 * Real.exp (a * 2)
  have h₁ : EdgeCoef.DistLe (rotate β) (rotate β') a (R * t) := dist_rotate ha h
  have h₂ : EdgeCoef.DistLe (rotate (rotate β)) (rotate (rotate β')) a (R * (R * t)) :=
    dist_rotate ha h₁
  have h₃ : EdgeCoef.DistLe (rotate (rotate (rotate β))) (rotate (rotate (rotate β'))) a
      (R * (R * (R * t))) := dist_rotate ha h₂
  have hmean := dist_mean (dist_mean h h₁) (dist_mean h₂ h₃)
  have he := dist_mean hmean (dist_adjoint hmean)
  simp only [average, selfAdjoint_as_mean, rotate_as_mean]
  convert he using 1
  unfold averageFactor R
  ring

private theorem formDist_swap {a t : ℝ} {κ κ' : Lattice → ℝ} (h : FormDistLe κ κ' a t) :
    FormDistLe (fun x => κ (swapAxes x)) (fun x => κ' (swapAxes x)) a t := by
  let e : Lattice ≃ Lattice := ⟨swapAxes, swapAxes, swapAxes_swapAxes, swapAxes_swapAxes⟩
  intro S
  simpa only [Finset.sum_map, Equiv.toEmbedding_apply, show ∀ x, e x = swapAxes x from fun _ => rfl,
    euclNorm_swap] using h (S.map e.toEmbedding)

private noncomputable def liftMap (raw : (Lattice → ℝ) → EdgeCoef) (κ : Lattice → ℝ) : EdgeCoef :=
  mean (average (raw κ)) (EdgeCoef.swap (average (raw (fun x => κ (swapAxes x)))))

private theorem liftMap_swap (raw : (Lattice → ℝ) → EdgeCoef) (κ : Lattice → ℝ) :
    liftMap raw (fun x => κ (swapAxes x)) = (liftMap raw κ).swap := by
  simp only [liftMap, swap_mean, swap_swap, swapAxes_swapAxes, mean_comm]

private theorem liftMap_turn (raw : (Lattice → ℝ) → EdgeCoef) (κ : Lattice → ℝ) :
    (liftMap raw κ).IsTurnInvariant := by
  rw [← fixed_iff_turn]
  simp only [liftMap, rotate_mean, average_turn, swap_turn (average_turn _)]

private theorem liftMap_adjoint (raw : (Lattice → ℝ) → EdgeCoef) (κ : Lattice → ℝ) :
    adjoint (liftMap raw κ) = liftMap raw κ := by
  simp only [liftMap, adjoint_mean, adjoint_swap, average_adj]

private theorem liftMap_data {raw : (Lattice → ℝ) → EdgeCoef} {F c}
    (h : ∀ κ, IsForm F κ → CoeffLiftData (raw κ) κ c) (κ : Lattice → ℝ) (hκ : IsForm F κ) :
    CoeffLiftData (liftMap raw κ) κ c := by
  let κ' (x : Lattice) := κ (swapAxes x)
  have h₁ := average_data (h κ hκ) hκ
  have h₂ := (average_data (h κ' hκ.swap) hκ.swap).swap
  simp only [κ', swapAxes_swapAxes] at h₂
  exact h₁.mean h₂

private theorem liftMap_bound {raw : (Lattice → ℝ) → EdgeCoef} {F a t} (ha : 0 ≤ a)
    (h : ∀ κ, IsForm F κ → (raw κ).DistLe 0 a t) (κ : Lattice → ℝ) (hκ : IsForm F κ) :
    (liftMap raw κ).DistLe 0 a (averageFactor a * t) := by
  have h₁ := average_dist ha (h κ hκ)
  have h₂ := dist_swap (average_dist ha (h _ hκ.swap))
  simpa only [liftMap, average_zero, show EdgeCoef.swap 0 = 0 from rfl, mean_self,
    add_self_div_two] using dist_mean h₁ h₂

private theorem liftMap_dist {raw : (Lattice → ℝ) → EdgeCoef} {F a K} (ha : 0 ≤ a)
    (h : ∀ κ κ' t, IsForm F κ → IsForm F κ' → FormDistLe κ κ' F.rate t →
      (raw κ).DistLe (raw κ') a (K * t)) (κ κ' : Lattice → ℝ) (t : ℝ)
    (hκ : IsForm F κ) (hκ' : IsForm F κ') (ht : FormDistLe κ κ' F.rate t) :
    (liftMap raw κ).DistLe (liftMap raw κ') a ((averageFactor a * K) * t) := by
  have h₁ := average_dist ha (h κ κ' t hκ hκ' ht)
  have h₂ := dist_swap (average_dist ha (h _ _ t hκ.swap hκ'.swap (formDist_swap ht)))
  simpa only [liftMap, add_self_div_two, mul_assoc] using dist_mean h₁ h₂

private theorem dist_weaken {β β' : EdgeCoef} {a c t B : ℝ}
    (h : β.DistLe β' a t) (hca : c ≤ a) (ht : t ≤ B) : β.DistLe β' c B := by
  intro S
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hca (euclNorm_nonneg z))) ?_).trans
    ((h S).trans ht)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _

theorem EdgeLift.proof : EdgeLift.Stmt := by
  intro F
  obtain ⟨A, b, M, γ, K, hb, hM, hγ, hK, hLap, hA, hAd⟩ := exists_positive_symbols F
  let a := b / 2
  have ha : 0 < a := half_pos hb
  have hab : a < b := by dsimp [a]; linarith
  obtain ⟨C, hC, hBound⟩ := coeff_edges_bound b a ha.le hab
  obtain ⟨J, hJ, hDist⟩ := coeff_edges_dist b a ha.le hab
  let raw (κ : Lattice → ℝ) := matrixCoefficient (A κ)
  have hdata (κ : Lattice → ℝ) (hκ : IsForm F κ) : CoeffLiftData (raw κ) κ γ := by
    obtain ⟨hs, hz, hcomp, hpos⟩ := hA κ hκ
    have hw := (waveSymbol_weighted F.rate_pos
      (show FormDistLe κ 0 F.rate F.upper from fun S => by simpa using hκ.decay S)).2.2
    refine ⟨coeff_edges_form hb hs hw hcomp, ?_, coeff_edges_lower hb hs hpos⟩
    intro i j
    simpa [hz, Matrix.one_apply, apply_ite Complex.re] using coeff_edges_mass hb hM.le hs i j
  have hrawlap : raw laplaceForm = edgeScalar 1 := by
    change matrixCoefficient (A laplaceForm) = _
    rw [← coeff_identity]
    ext z i j
    simp only [matrixCoefficient, hLap]
  let β := liftMap raw
  let R := averageFactor a
  have hR : 0 < R := averageFactor_pos a
  have hβb (κ : Lattice → ℝ) (hκ : IsForm F κ) : (β κ).DistLe 0 a (R * (C * M)) :=
    liftMap_bound ha.le (fun κ hk => hBound M (A κ) hM.le (hA κ hk).1) κ hκ
  have hβd (κ κ' : Lattice → ℝ) (t : ℝ) (hκ : IsForm F κ) (hκ' : IsForm F κ')
      (ht : FormDistLe κ κ' F.rate t) :
      (β κ).DistLe (β κ') a ((R * (J * K)) * t) := by
    apply liftMap_dist ha.le _ κ κ' t hκ hκ' ht
    intro u v s hu hv hd
    have hs : 0 ≤ s := by simpa using hd ∅
    simpa only [mul_assoc] using hDist M M (K * s) (A u) (A v)
      (mul_nonneg hK.le hs) (hA u hu).1 (hA v hv).1 (hAd u v s hu hv hd)
  obtain ⟨c', B', hc', hB', hinv⟩ := exists_edge_inverse a (R * (C * M)) γ ha (by positivity) hγ
  let c := min a (min γ c')
  let B := max (R * (C * M)) (max B' (R * (J * K)))
  have hc : 0 < c := lt_min ha (lt_min hγ hc')
  have hB : 0 < B := hB'.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hca : c ≤ a := min_le_left _ _
  have hcγ : c ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc' : c ≤ c' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β, c, B, hc, hB, ?_, ?_, ?_⟩
  · simp [β, liftMap, laplace_swap, hrawlap, average_identity, identity_swap, mean_self]
  · intro κ hκ
    obtain ⟨hform, hmass, hlow⟩ := liftMap_data hdata κ hκ
    obtain ⟨G, hGb, hGe⟩ := hinv (β κ) (hβb κ hκ) hlow
    refine ⟨⟨?_, hform, hmass, ?_, dist_weaken (hβb κ hκ) hca (le_max_left _ _),
      ⟨G, dist_weaken hGb hcc' ((le_max_left _ _).trans (le_max_right _ _)), hGe⟩,
      liftMap_turn raw κ⟩, liftMap_swap raw κ⟩
    · intro z i j
      exact congrFun (congrFun (congrFun (liftMap_adjoint raw κ) z) i) j
    · intro S h
      exact (mul_le_mul_of_nonneg_right hcγ (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
        (hlow S h)
  · intro κ κ' t hκ hκ' ht
    have ht0 : 0 ≤ t := by simpa using ht ∅
    exact dist_weaken (hβd κ κ' t hκ hκ' ht) hca
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) ht0)

end SigmaModel
