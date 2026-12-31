module

public import SigmaModel.Proofs.Compact.LocalCentres.WeightedComposition
public import SigmaModel.Proofs.Loc.Score.GoodCharts

/-!
# Normalized orientation averages (P2:L1078–1082)

A finite average of close unit vectors can be normalized. Product-weighted
site derivatives survive both the average and the radial normalization.
-/

public section

open SigmaModel.Compact
open Set Filter
open scoped Topology

namespace SigmaModel.CompactLocalCentres

variable {X J : Type*} [Fintype J] [Nonempty J] {n : ℕ}

@[expose] noncomputable def averageSpin (F : J → Config X n → Sph n) (q : Config X n) : Amb n :=
  (Fintype.card J : ℝ)⁻¹ • ∑ j, (F j q : Amb n)

@[expose] noncomputable def normalizedAvg (F : J → Config X n → Sph n)
    (fallback : Config X n → Sph n) (q : Config X n) : Sph n := by
  classical
  exact if h : averageSpin F q ≠ 0 then unitSpin (averageSpin F q) h else fallback q

private theorem sphere_norm (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
  have h := q.property
  rwa [Metric.mem_sphere, dist_zero_right] at h

theorem averageSpin_dist (F : J → Config X n → Sph n) (q : Config X n)
    (e : Sph n) (d : ℝ) (h : ∀ j, ‖(F j q : Amb n) - e‖ ≤ d) :
    ‖averageSpin F q - (e : Amb n)‖ ≤ d := by
  have hp : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (∑ _j : J, (e : Amb n)) = (Fintype.card J : ℝ) • (e : Amb n) := by
    rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  unfold averageSpin
  rw [show ((Fintype.card J : ℝ)⁻¹ • ∑ j, (F j q : Amb n)) - e =
      (Fintype.card J : ℝ)⁻¹ • ∑ j, ((F j q : Amb n) - e) by
    rw [Finset.sum_sub_distrib, he, smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have hsum : ‖∑ j, ((F j q : Amb n) - e)‖ ≤ (Fintype.card J : ℝ) * d := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : J, d := Finset.sum_le_sum (fun j _ => h j)
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul])

theorem norm_averageSpin_le (F : J → Config X n → Sph n) (q : Config X n) :
    ‖averageSpin F q‖ ≤ 1 := by
  have hp : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold averageSpin
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have h := norm_sum_le (Finset.univ : Finset J) fun j => (F j q : Amb n)
  simp only [sphere_norm, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)).trans_eq
    (inv_mul_cancel₀ hp.ne')

theorem normalizedAvg_dist (F : J → Config X n → Sph n)
    (fallback : Config X n → Sph n) (q : Config X n) (e : Sph n) (d : ℝ)
    (hd : d < 1) (h : ∀ j, ‖(F j q : Amb n) - e‖ ≤ d) :
    ‖(normalizedAvg F fallback q : Amb n) - e‖ ≤ 2 * d := by
  have he := averageSpin_dist F q e d h
  have hpos : 0 < ‖averageSpin F q‖ := by
    have h' := norm_sub_norm_le (e : Amb n) (averageSpin F q)
    rw [sphere_norm, norm_sub_rev] at h'
    linarith
  unfold normalizedAvg
  rw [dite_eq_left (norm_ne_zero_iff.mp hpos.ne')]
  exact LocScore.normalize_near_spin _ e he hpos

omit [Nonempty J] in
theorem normalizedExtension_averageSpin (F : J → Config X n → Sph n) :
    normalizedExtension (averageSpin F) =
      fun w => (Fintype.card J : ℝ)⁻¹ •
        ∑ j, normalizedExtension (fun q => (F j q : Amb n)) w := by
  classical
  funext w
  by_cases hw : ∀ x, w x ≠ 0
  · simp [normalizedExtension, hw, averageSpin]
  · simp [normalizedExtension, hw]

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] [Nonempty J] in
theorem averageSpin_smooth (F : J → Config X n → Sph n) (D : Set (Config X n))
    (h : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (F j q : Amb n)))
      (ambientChart D)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (averageSpin F)) (ambientChart D) := by
  rw [normalizedExtension_averageSpin]
  exact (ContDiffOn.sum fun j _ => h j).const_smul _

theorem averageSpin_jet (F : J → Config X n → Sph n) (D : Set (Config X n))
    (hD : IsOpen D)
    (h : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (F j q : Amb n)))
      (ambientChart D))
    (q : Config X n) (hq : q ∈ D) {m : ℕ} (I : Fin m → X) (v : Fin m → Amb n)
    (C : ℝ) (hC : ∀ j, ‖jet (fun q => (F j q : Amb n)) q I v‖ ≤ C) :
    ‖jet (averageSpin F) q I v‖ ≤ C := by
  have hp : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs (j : J) : ContDiffAt ℝ m (normalizedExtension (fun q => (F j q : Amb n)))
      (fun x => (q x : Amb n)) :=
    ((h j).contDiffAt ((isOpen_ambientChart D hD).mem_nhds
      (ambientChart_coe D q hq))).of_le (by simp)
  unfold jet
  rw [normalizedExtension_averageSpin,
    iteratedFDeriv_const_smul_apply' (ContDiffAt.sum fun j _ => hs j),
    iteratedFDeriv_fun_sum_apply (fun j _ => hs j),
    smul_apply, sum_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have hsum : ‖∑ j, jet (fun q => (F j q : Amb n)) q I v‖ ≤ (Fintype.card J : ℝ) * C := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : J, C := Finset.sum_le_sum (fun j _ => hC j)
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul])

theorem hat_ambient_smooth {v : Amb n} (hv : v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) hat v :=
  (((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id)

omit [Nonempty J] [DecidableEq X] in
theorem normalizedAvg_smooth (F : J → Config X n → Sph n)
    (fallback : Config X n → Sph n) (D : Set (Config X n)) (hD : IsOpen D)
    (h : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (F j q : Amb n)))
      (ambientChart D))
    (hne : ∀ q ∈ D, averageSpin F q ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (normalizedAvg F fallback q : Amb n)))
      (ambientChart D) := by
  apply (isOpen_ambientChart D hD).contDiffOn_iff.mpr
  intro w hw
  have he : normalizedExtension (fun q => (normalizedAvg F fallback q : Amb n)) =ᶠ[𝓝 w]
      hat ∘ normalizedExtension (averageSpin F) := by
    filter_upwards [(isOpen_ambientChart D hD).mem_nhds hw] with v hv
    obtain ⟨hnz, hq⟩ := hv
    rw [normalizedExtension, dite_eq_left hnz]
    change (normalizedAvg F fallback (fun x => unitSpin (v x) (hnz x)) : Amb n) =
      hat (normalizedExtension (averageSpin F) v)
    rw [normalizedExtension, dite_eq_left hnz, normalizedAvg, dite_eq_left (hne _ hq)]
    rfl
  have hne' : normalizedExtension (averageSpin F) w ≠ 0 := by
    obtain ⟨hnz, hq⟩ := hw
    rw [normalizedExtension, dite_eq_left hnz]
    exact hne _ hq
  exact ((hat_ambient_smooth hne').comp w ((averageSpin_smooth F D h).contDiffAt
    ((isOpen_ambientChart D hD).mem_nhds hw))).congr_of_eventuallyEq he

theorem hat_outer_bound_range (n : ℕ) (r : ℕ) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : Amb n, (1 / 2 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ M →
      ∀ m : ℕ, m ≤ r → ‖iteratedFDeriv ℝ m hat v‖ ≤ B := by
  let K : Set (Amb n) := {v | (1 / 2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ M}
  let U : Set (Amb n) := {0}ᶜ
  have hKclosed : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hK : IsCompact K := (isCompact_closedBall (0 : Amb n) M).of_isClosed_subset
    hKclosed (fun v hv => by simpa [Metric.mem_closedBall, dist_zero_right] using hv.2)
  have hKU : K ⊆ U := fun v hv => norm_ne_zero_iff.mp (by linarith [hv.1])
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (hat (n := n)) U :=
    hU.contDiffOn_iff.mpr fun v hv => hat_ambient_smooth hv
  have hbound (m : Fin (r + 1)) : ∃ B : ℝ, ∀ v ∈ K, ‖iteratedFDeriv ℝ m.val hat v‖ ≤ B := by
    exact hK.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hs hU (by simp)).mono hKU)
  choose A hA using hbound
  refine ⟨1 + ∑ m, |A m|, by positivity, ?_⟩
  intro v hv hv' m hm
  calc
    _ ≤ A ⟨m, by omega⟩ := hA ⟨m, by omega⟩ v ⟨hv, hv'⟩
    _ ≤ |A ⟨m, by omega⟩| := le_abs_self _
    _ ≤ ∑ i, |A i| := Finset.single_le_sum (f := fun i => |A i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    _ ≤ _ := le_add_of_nonneg_left (by norm_num)

theorem hat_outer_bound (n : ℕ) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : Amb n, (1 / 2 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ 1 →
      ∀ m : ℕ, m ≤ r → ‖iteratedFDeriv ℝ m hat v‖ ≤ B :=
  hat_outer_bound_range n r 1

theorem normalizedAvg_jet_weighted (F : J → Config X n → Sph n)
    (fallback : Config X n → Sph n) (D : Set (Config X n)) (hD : IsOpen D)
    (h : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (F j q : Amb n)))
      (ambientChart D))
    (hne : ∀ q ∈ D, averageSpin F q ≠ 0)
    (q : Config X n) (hq : q ∈ D) {m : ℕ} (hm : 0 < m)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (houter : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ‖iteratedFDeriv ℝ k hat (averageSpin F q)‖ ≤ B)
    (hinner : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ (I : Fin k → X) (v : Fin k → Amb n),
      (∀ i, ‖v i‖ ≤ 1) → ∀ j,
      ‖jet (fun q => (F j q : Amb n)) q I v‖ ≤ C * ∏ i, W (I i))
    (I : Fin m → X) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖jet (fun q => (normalizedAvg F fallback q : Amb n)) q I v‖ ≤
      Fintype.card (OrderedFinpartition m) * B * (max 1 C) ^ m * ∏ i, W (I i) := by
  let a : X → Amb n := fun x => (q x : Amb n)
  let U := normalizedExtension (averageSpin F)
  have ha := ambientChart_coe D q hq
  have ho := isOpen_ambientChart D hD
  have he : normalizedExtension (fun q => (normalizedAvg F fallback q : Amb n)) =ᶠ[𝓝 a]
      hat ∘ U := by
    filter_upwards [ho.mem_nhds ha] with v hv
    obtain ⟨hnz, hread⟩ := hv
    rw [normalizedExtension, dite_eq_left hnz]
    change (normalizedAvg F fallback (fun x => unitSpin (v x) (hnz x)) : Amb n) =
      hat (normalizedExtension (averageSpin F) v)
    rw [normalizedExtension, dite_eq_left hnz, normalizedAvg, dite_eq_left (hne _ hread)]
    rfl
  have hUa : U a = averageSpin F q := normalizedExtension_coe _ q
  unfold jet
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
  exact weighted_site_comp U hat a hm
    (((averageSpin_smooth F D h).contDiffAt (ho.mem_nhds ha)).of_le (by simp))
    ((hat_ambient_smooth (hUa.symm ▸ hne q hq)).of_le (by simp)) C B hC hB W hW
    (fun k hk hk' I v hv => averageSpin_jet F D hD h q hq I v _
      (hinner k hk hk' I v hv))
    (fun k hk hk' => by rw [hUa]; exact houter k hk hk') I v hv

end SigmaModel.CompactLocalCentres

