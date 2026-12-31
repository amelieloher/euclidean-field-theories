module

public import Phi44Eps.Proofs.S8.Mass.Response
import Phi44Eps.Proofs.S1314.MassDerivative.Finite
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S8.Replica.Derivative
import Phi44Eps.Proofs.S8.Replica.Main
import Phi44Eps.Proofs.S8.Replica.Sums

/-!
# The inequality e.magn.large on the lattice

Paper `paper/phi44eps.tex`, lines 4885–4937. The inequality for one site holds in every finite set that contains the origin. The mean of a word is a polynomial in the moments, so it passes to the free state (`mean_free_site`); then it is
summed over `k` and `l`. Only this step uses a finite volume; the identity e.magn.u for `u = χ_R + ∑_i J_R(i) 𝒯(i)` is that of Section 8 on `ℤ³`. Result: if `λ̄ = λ + A(0) + D_R(0) < 0`, then `(-λ̄/200) 𝒯(0) ≤ u` (`total_ge`).

The passage from finite sets to the free state is that of `S8/Replica/FreeWords.lean`, where the lemmas are private.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.MassDerivative

open ReplicaWords InsertionMass

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

/-! ### From finite sets to the free state -/

private theorem hasExpMoments_boxLaw (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) : HasExpMoments (boxLaw g b J Λ 0) :=
  ⟨FreeState.isProbabilityMeasure_boxLaw hgb J Λ 0, fun s C => by
    obtain ⟨K, h⟩ := FreeState.exists_expBound_boxLaw hgb hJ (h := 0) (H := 0) (by simp) s C
    exact (h Λ).1⟩

private theorem hasExpMoments_finite (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) : HasExpMoments (ferroLaw g b (kernelMatrix J Λ) 0) :=
  (correlationInequalitiesGriffiths Λ g).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ) |>.1

private theorem measurable_listProd {X : Type*} (A : List X) : Measurable fun φ : X → ℝ => (A.map φ).prod := by
  simp only [← Fin.prod_univ_fun_getElem]
  fun_prop

private theorem moment_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (A : List Λ) :
    moment (boxLaw g b J Λ 0) (A.map (Subtype.val : Λ → Site)) = moment (ferroLaw g b (kernelMatrix J Λ) 0) A := by
  rw [moment, FreeState.integral_boxLaw _ _ _ _ _ (measurable_listProd _)]
  have h (φ : Λ → ℝ) (x : Λ) : extendZero Λ φ x = φ x := by simp [extendZero]
  simp only [List.map_map, Function.comp_def, h]
  rfl

private theorem mean_boxLaw (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (w : List (Bool × Λ)) :
    mean (boxLaw g b J Λ 0) (moveWord (Subtype.val : Λ → Site) w) = mean (ferroLaw g b (kernelMatrix J Λ) 0) w := by
  rw [mean_eq (hasExpMoments_boxLaw hgb hJ Λ), mean_eq (hasExpMoments_finite hgb hJ Λ)]
  exact twoCopy_map (Subtype.val : Λ → Site) (moment_boxLaw g b J Λ) w [] []

private theorem exists_lift {Λ : Finset Site} (w : List (Bool × Site)) (hw : ∀ u ∈ w, u.2 ∈ Λ) : ∃ w' : List (Bool × Λ), moveWord (Subtype.val : Λ → Site) w' = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons u w ih =>
    obtain ⟨w', h⟩ := ih fun v hv => hw v (List.mem_cons_of_mem _ hv)
    exact ⟨(u.1, ⟨u.2, hw u List.mem_cons_self⟩) :: w', by rw [moveWord_cons, h]⟩

private theorem eventually_sites (w : List (Bool × Site)) : ∀ᶠ Λ : Finset Site in atTop, ∀ u ∈ w, u.2 ∈ Λ := by
  classical
  filter_upwards [eventually_ge_atTop (w.map Prod.snd).toFinset] with Λ hΛ u hu
  exact hΛ (List.mem_toFinset.2 (List.mem_map_of_mem hu))

private theorem tendsto_mean (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (w : List (Bool × Site)) :
    Tendsto (fun Λ : Finset Site => mean (boxLaw g b J Λ 0) w) atTop (𝓝 (mean (freeState g b J 0) w)) := by
  simp only [mean_eq (hasExpMoments_boxLaw hgb hJ _), mean_eq (hasExpMoments_free hgb hJ)]
  refine tendsto_twoCopy (fun A => ?_) w [] []
  simp only [moment_eq_spinMoment]
  exact FreeInequalities.tendsto_spinMoment hgb hJ _ _

/-- The inequality for one site, for words and the free state. -/
private theorem mean_free_site (hgb : IsFerroParam g b) (ht : g < ⊤) (hJ : IsInteractionKernel J) (h0 : 0 < J 0) (w : List (Bool × Site)) :
    201 / 200 * (J 0 / g.toReal) * mean (freeState g b J 0) ((true, 0) :: (false, 0) :: w) ≤
      mean (freeState g b J 0) ((true, 0) :: (true, 0) :: (true, 0) :: (false, 0) :: w) + mean (freeState g b J 0) ((false, 0) :: (false, 0) :: (true, 0) :: (false, 0) :: w) := by
  refine le_of_tendsto_of_tendsto ((tendsto_mean hgb hJ _).const_mul _) ((tendsto_mean hgb hJ _).add (tendsto_mean hgb hJ _)) ?_
  filter_upwards [eventually_sites ((true, 0) :: w)] with Λ hΛ
  have ho : (0 : Site) ∈ Λ := hΛ _ List.mem_cons_self
  obtain ⟨w', rfl⟩ := exists_lift w fun u hu => hΛ u (List.mem_cons_of_mem _ hu)
  have hμ := hasExpMoments_finite hgb hJ Λ
  set p : Bool × Λ := (true, ⟨0, ho⟩) with hp
  set m : Bool × Λ := (false, ⟨0, ho⟩) with hm
  have e0 := mean_boxLaw hgb hJ Λ (p :: m :: w')
  have e1 := mean_boxLaw hgb hJ Λ (p :: p :: p :: m :: w')
  have e2 := mean_boxLaw hgb hJ Λ (m :: m :: p :: m :: w')
  simp only [moveWord_cons, hp, hm] at e0 e1 e2
  rw [e0, e1, e2]
  have hJo : kernelMatrix J Λ ⟨0, ho⟩ ⟨0, ho⟩ = J 0 := by simp [kernelMatrix]
  have h := integral_word_site_nonneg hgb.1 ht b (isFerromagnetic_kernelMatrix hJ Λ) (o := ⟨0, ho⟩) (by rw [hJo]; exact h0) w'
  rw [hJo] at h
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 ≠ (0 : ℝ) := by positivity
  have hsq (ψ : (Λ → ℝ) × (Λ → ℝ)) : ψ.1 ⟨0, ho⟩ ^ 2 + ψ.2 ⟨0, ho⟩ ^ 2 = letter p ψ * letter p ψ + letter m ψ * letter m ψ := by
    simp only [hp, hm, letter_true, letter_false, plusField, minusField]
    field_simp
    rw [pow_two (√2), h2]
    ring
  have e (ψ : (Λ → ℝ) × (Λ → ℝ)) : word (p :: m :: w') ψ * siteFactor (J 0 / g.toReal) (ψ.1 ⟨0, ho⟩, ψ.2 ⟨0, ho⟩) =
      word (p :: p :: p :: m :: w') ψ + word (m :: m :: p :: m :: w') ψ - 201 / 200 * (J 0 / g.toReal) * word (p :: m :: w') ψ := by
    rw [siteFactor, hsq]
    simp only [word_cons]
    ring
  have i1 := integrable_word hμ (p :: p :: p :: m :: w')
  have i2 := integrable_word hμ (m :: m :: p :: m :: w')
  have i3 := (integrable_word hμ (p :: m :: w')).const_mul (201 / 200 * (J 0 / g.toReal))
  have h4 := integral_sub (i1.add i2) i3
  have h5 := integral_add i1 i2
  simp only [Pi.add_apply] at h4
  rw [integral_congr_ae (.of_forall e), h4, h5, integral_const_mul] at h
  exact sub_nonneg.1 h

/-! ### The sum over the sites -/

variable {ε lam R : ℝ}

/-- **The inequality e.magn.large**: `(-λ̄/200) 𝒯(0) ≤ χ_R + ∑_i J_R(i) 𝒯(i)` if `λ̄ < 0`. -/
theorem total_ge (hp : IsFlowParam ε g lam) (ht : g < ⊤) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hl : lam + kineticKernel ε 0 + cutKernel ε R 0 < 0) :
    -(lam + kineticKernel ε 0 + cutKernel ε R 0) / 200 * pairSum ε g lam R 0 ≤ cutChi ε g lam R + ∑' i, bondKernel ε R i * pairSum ε g lam R i := by
  have hε := range hp
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  have hG : 0 < g.toReal := ENNReal.toReal_pos hp.2.2.1.ne' ht.ne
  have hJ0 : interactionKernel ε lam (cutKernel ε R) 0 = -(lam + kineticKernel ε 0 + cutKernel ε R 0) := by
    simp only [interactionKernel, ite_true]
    ring
  set l := lam + kineticKernel ε 0 + cutKernel ε R 0 with hldef
  have hs := ReplicaWords.summable_cut hε hp.2.2 hR hχ
  have hsum (w : List (Bool × Site)) (hw : wordSign w = -1) : Summable fun p : Site × Site => mean (cutLaw ε g lam R 0) ((true, p.1) :: (false, p.2) :: w) := by
    obtain ⟨K, hK⟩ := exists_cluster_le hp.2.2 hJ hs w.length
    exact (hK w le_rfl hw).1
  -- the inequality for the sums
  have h1 : 201 / 200 * (-l / g.toReal) * pairSum ε g lam R 0 ≤
      replicaSum (cutLaw ε g lam R 0) 0 0 (fun ψ => plusField ψ 0 ^ 2) + replicaSum (cutLaw ε g lam R 0) 0 0 fun ψ => minusField ψ 0 ^ 2 := by
    have e0 : pairSum ε g lam R 0 = cluster (cutLaw ε g lam R 0) [(true, 0), (false, 0)] := ReplicaWords.replicaSum_eq _ 0 0 [] fun ψ => (word_nil ψ).symm
    have e1 : replicaSum (cutLaw ε g lam R 0) 0 0 (fun ψ => plusField ψ 0 ^ 2) = cluster (cutLaw ε g lam R 0) [(true, 0), (false, 0), (true, 0), (true, 0)] :=
      ReplicaWords.replicaSum_eq _ 0 0 [(true, 0), (true, 0)] fun ψ => by simp only [word_cons, word_nil, letter_true]; ring
    have e2 : replicaSum (cutLaw ε g lam R 0) 0 0 (fun ψ => minusField ψ 0 ^ 2) = cluster (cutLaw ε g lam R 0) [(true, 0), (false, 0), (false, 0), (false, 0)] :=
      ReplicaWords.replicaSum_eq _ 0 0 [(false, 0), (false, 0)] fun ψ => by simp only [word_cons, word_nil, letter_false]; ring
    have s0 := hsum [(true, 0), (false, 0)] (by simp [wordSign, sgn])
    have s1 := hsum [(true, 0), (false, 0), (true, 0), (true, 0)] (by simp [wordSign, sgn])
    have s2 := hsum [(true, 0), (false, 0), (false, 0), (false, 0)] (by simp [wordSign, sgn])
    rw [e0, e1, e2, cluster, cluster, cluster, ← tsum_mul_left, ← s1.tsum_add s2]
    refine (s0.mul_left _).tsum_le_tsum (fun p => ?_) (s1.add s2)
    have h := mean_free_site hp.2.2 ht hJ (by rw [hJ0]; exact neg_pos.2 hl) [(true, p.1), (false, p.2)]
    rw [hJ0] at h
    have p2 (x y : Bool × Site) : ([x, y, (true, p.1), (false, p.2)] : List (Bool × Site)).Perm [(true, p.1), (false, p.2), x, y] :=
      List.perm_append_comm (l₁ := [x, y]) (l₂ := [(true, p.1), (false, p.2)])
    have p4 (z : Bool × Site) : ([z, z, (true, 0), (false, 0), (true, p.1), (false, p.2)] : List (Bool × Site)).Perm [(true, p.1), (false, p.2), (true, 0), (false, 0), z, z] :=
      (List.perm_append_comm (l₁ := [z, z]) (l₂ := [(true, 0), (false, 0), (true, p.1), (false, p.2)])).trans
        ((List.perm_append_comm (l₁ := [(true, 0), (false, 0)]) (l₂ := [(true, p.1), (false, p.2)])).append_right [z, z])
    rw [mean_perm _ (p2 _ _), mean_perm _ (p4 (true, 0)), mean_perm _ (p4 (false, 0))] at h
    exact h
  -- the identity e.magn.u
  obtain ⟨p1, -, -, p4⟩ := replicaIntegrationByParts ε hε g lam R hp.2.2.1 ht hR hχ
  have h2 := (p1 0 0).2
  have hr := (replicaDerivatives ε hε g lam R hp.2.2 hR hχ).2.1
  have e3 : replicaSum (cutLaw ε g lam R 0) 0 0 (fun ψ => minusField ψ 0 ^ 2 + 3 * plusField ψ 0 ^ 2) =
      replicaSum (cutLaw ε g lam R 0) 0 0 (fun ψ => minusField ψ 0 ^ 2) + 3 * replicaSum (cutLaw ε g lam R 0) 0 0 fun ψ => plusField ψ 0 ^ 2 := by
    have s1 := (hr 0 0 0 0 1).1
    have s2 := (hr 0 0 0 1 0).1
    simp only [mul_zero, pow_zero, mul_one, one_mul] at s1 s2
    have hw (τ : Bool) (p : Site × Site) : Integrable (word [(true, p.1), (false, p.2), (true, 0), (false, 0), (τ, 0), (τ, 0)]) ((cutLaw ε g lam R 0).prod (cutLaw ε g lam R 0)) :=
      integrable_word (hasExpMoments_free hp.2.2 hJ) _
    have w1 (p : Site × Site) (ψ : Field × Field) : word [(true, p.1), (false, p.2), (true, 0), (false, 0), (false, 0), (false, 0)] ψ =
        plusField ψ p.1 * minusField ψ p.2 * plusField ψ 0 * minusField ψ 0 * minusField ψ 0 ^ 2 := by
      simp only [word_cons, word_nil, letter_true, letter_false]
      ring
    have w2 (p : Site × Site) (ψ : Field × Field) : word [(true, p.1), (false, p.2), (true, 0), (false, 0), (true, 0), (true, 0)] ψ =
        plusField ψ p.1 * minusField ψ p.2 * plusField ψ 0 * minusField ψ 0 * plusField ψ 0 ^ 2 := by
      simp only [word_cons, word_nil, letter_true, letter_false]
      ring
    rw [replicaSum, replicaSum, replicaSum, ← tsum_mul_left, ← s1.tsum_add (s2.mul_left 3)]
    refine tsum_congr fun p => ?_
    rw [← integral_const_mul, ← integral_add ((hw false p).congr (.of_forall (w1 p))) (((hw true p).congr (.of_forall (w2 p))).const_mul 3)]
    exact integral_congr_ae (.of_forall fun ψ => by ring)
  have e4 : ∑' m : Site, bondKernel ε R (0 - m) * pairSum ε g lam R (0 - m) = ∑' m, bondKernel ε R m * pairSum ε g lam R m :=
    (Equiv.subLeft (0 : Site)).tsum_eq fun m => bondKernel ε R m * pairSum ε g lam R m
  change l * pairSum ε g lam R (0 - 0) + _ = cutChi ε g lam R + ∑' m : Site, bondKernel ε R (0 - m) * pairSum ε g lam R (0 - m) at h2
  rw [sub_zero, e4, e3, p4] at h2
  rw [p4] at h1
  rw [← h2]
  have h3 := mul_le_mul_of_nonneg_left h1 hG.le
  have e5 : g.toReal * (201 / 200 * (-l / g.toReal) * pairSum ε g lam R 0) = 201 / 200 * -l * pairSum ε g lam R 0 := by field_simp
  rw [e5] at h3
  linarith only [h3]

end Phi44Eps.Proofs.MassDerivative
