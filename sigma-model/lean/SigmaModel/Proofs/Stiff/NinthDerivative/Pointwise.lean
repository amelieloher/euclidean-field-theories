module

public import SigmaModel.Proofs.Stiff.NinthDerivative.Integrand
public import SigmaModel.Proofs.Stiff.NinthDerivative.Bounds
public import SigmaModel.Proofs.Stiff.WallLimit.Radial
import SigmaModel.Proofs.Compact.PassExtension.Calculus
import SigmaModel.Proofs.Drift.Ward.Jets
import SigmaModel.Proofs.Hist.Insertion.Affine
import SigmaModel.Proofs.Hist.Trial.Ambient

/-!
# Pointwise derivative bounds for the regular integrand (P2:L2697–2706)

Each derivative in the coarse field of order at most nine is bounded by a power of `b`, times
the integrand, times one plus the weighted sum of the twentieth powers of the wall factors.
The constants do not depend on the volume.
-/

public section

open MeasureTheory Filter Set
open SigmaModel.Compact SigmaModel.CompactMinimumTools SigmaModel.Stiff SigmaModel.Hist
open SigmaModel.HistoryRegularIntegral SigmaModel.ConditionalWallLimit
open scoped Topology

namespace SigmaModel.RegularNinthDerivative

noncomputable section

variable {g : Grid} {d : ℕ}

/-- The constants of the single site functions. -/
structure Sizes (d : ℕ) (t : Tests) (χ : PassProfile (2*t.σ^2) (4*t.σ^2)) where
  hatC : ℝ
  wallC : ℝ
  penC : ℝ
  hatC_nonneg : 0 ≤ hatC
  wallC_nonneg : 0 ≤ wallC
  penC_nonneg : 0 ≤ penC
  hat_le : ∀ j ≤ 9, ∀ x : Amb (d+1), ‖x‖ = 1 →
    ‖iteratedFDeriv ℝ j (Compact.hat (n := d+1)) x‖ ≤ hatC
  wall_le : ∀ j, 1 ≤ j → j ≤ 9 → ∀ u, 0 ≤ u → u < 2 * t.σ ^ 2 →
    |iteratedDeriv j t.wall u| ≤ wallC * (1 + t.wall u) ^ (j + 1)
  pen_le : ∀ j ≤ 9, ∀ u ∈ Icc 0 (2 * t.σ ^ 2), ‖iteratedFDeriv ℝ j (penExtension t χ) u‖ ≤ penC

theorem exists_sizes (d : ℕ) {t : Tests} (ht : t.Valid)
    (χ : PassProfile (2*t.σ^2) (4*t.σ^2)) : Nonempty (Sizes d t χ) := by
  have hk : 0 < t.kpen * t.δ := mul_pos ht.2.1 ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Compact.hat (n := d+1)) {x | x ≠ 0} :=
    fun x hx => (hat_contDiffAt hx).contDiffWithinAt
  obtain ⟨H, hH, h1⟩ := exists_compact_jets (f := Compact.hat (n := d+1))
    (s := {x | x ≠ 0}) (K := Metric.sphere 0 1) isOpen_ne hsm (isCompact_sphere 0 1)
    (fun x hx h0 => by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx
      exact zero_ne_one hx) 9
  obtain ⟨W, hW, h2⟩ := wall_jets_le ht 9
  obtain ⟨P, hP, h3⟩ := exists_compact_jets (f := penExtension t χ) (s := univ)
    (K := Icc 0 (2 * t.σ ^ 2)) isOpen_univ (penExtension_contDiff hk χ).contDiffOn
    isCompact_Icc (subset_univ _) 9
  exact ⟨⟨H, W, P, hH, hW, hP,
    fun j hj x hx => h1 j hj x (mem_sphere_zero_iff_norm.2 hx), h2, h3⟩⟩

/-- The number of ordered partitions of the sets of at most nine elements. -/
@[expose] def partCount : ℝ := ∑ s ∈ Finset.range 10, (Fintype.card (OrderedFinpartition s) : ℝ)

theorem partCount_nonneg : 0 ≤ partCount := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem card_le_partCount {s : ℕ} (hs : s ≤ 9) :
    (Fintype.card (OrderedFinpartition s) : ℝ) ≤ partCount :=
  Finset.single_le_sum (f := fun s => (Fintype.card (OrderedFinpartition s) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 (by omega))

/-- The constant of one derivative of the exponent. -/
@[expose] def blockC {d : ℕ} {t : Tests} {χ : PassProfile (2*t.σ^2) (4*t.σ^2)}
    (z : Sizes d t χ) (Ks Ch : ℝ) : ℝ :=
  z.hatC + Ch + partCount * (1 + Ks) ^ 9 * (z.wallC + z.penC) + 1

/-- The constant of one derivative of the integrand. -/
@[expose] def jetC {d : ℕ} {t : Tests} {χ : PassProfile (2*t.σ^2) (4*t.σ^2)}
    (z : Sizes d t χ) (Ks Ch R : ℝ) : ℝ := partCount * (blockC z Ks Ch * (R + 2)) ^ 9

/-- The decay factor from a fine site to a block. -/
@[expose] def decay (g : Grid) (ac : ℝ) (x : g.X) (Y : g.Y) : ℝ :=
  Real.exp (-ac * siteDist (g.index x) Y)

theorem decay_pos (ac : ℝ) (x : g.X) (Y : g.Y) : 0 < decay g ac x Y := Real.exp_pos _

theorem decay_le_one {ac : ℝ} (hac : 0 ≤ ac) (x : g.X) (Y : g.Y) : decay g ac x Y ≤ 1 := by
  refine Real.exp_le_one_iff.2 ?_
  have h : (0 : ℝ) ≤ siteDist (g.index x) Y := Nat.cast_nonneg _
  nlinarith

/-- The centre and history bounds used at one coarse field. -/
structure Controls (D : ConditionalData g d) (ac Ks Ch : ℝ) : Prop where
  b_one : 1 ≤ D.b
  ac_nonneg : 0 ≤ ac
  Ks_nonneg : 0 ≤ Ks
  Ch_nonneg : 0 ≤ Ch
  centres : ∀ V ∈ chart (2 * D.tests.τ), ∀ x (m : ℕ), 1 ≤ m → m ≤ 9 →
    ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ j, ‖v j‖ ≤ 1) → ∀ j,
      ‖jet (fun W => (D.centres W x : Amb (d+1))) V I v‖ ≤ Ks * decay g ac x (I j)
  history : ∀ q ∈ chart D.tests.τ, ∀ V ∈ chart (2 * D.tests.τ), ∀ (m : ℕ), 1 ≤ m → m ≤ 9 →
    ∀ (I : Fin m → g.Y) (v : Fin m → Amb (d+1)), (∀ j, ‖v j‖ ≤ 1) →
      |Hist.jointJet (fun r => Real.log (D.Z r)) (q, V) (Sum.inr ∘ I) v| ≤ Ch

variable {D : ConditionalData g d}

/-! ## The three parts of the exponent -/

section Parts

variable {s : ℕ} (I : Fin s → g.Y) (v : Fin s → Amb (d+1))

/-- The directions of the coarse derivative. -/
@[expose] def dirs : Fin s → (g.Y → Amb (d+1)) := fun j => Pi.single (I j) (v j)

theorem noise_part {t : Tests} {χ : PassProfile (2*t.σ^2) (4*t.σ^2)} (z : Sizes d t χ)
    (hs : 1 ≤ s) (hs9 : s ≤ 9) (hv : ∀ j, ‖v j‖ ≤ 1) (V : Config g.Y (d+1))
    (m : g.Y → Amb (d+1)) (hm : ∀ Y, ‖m Y‖ = 1) :
    ContDiffAt ℝ s (fun w : g.Y → Amb (d+1) => ∑ Y, inner ℝ (m Y) (Compact.hat (w Y)))
        (fun Y => (V Y : Amb (d+1))) ∧
      |iteratedFDeriv ℝ s (fun w : g.Y → Amb (d+1) => ∑ Y, inner ℝ (m Y) (Compact.hat (w Y)))
        (fun Y => (V Y : Amb (d+1))) (dirs I v)| ≤ z.hatC := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  have h0 (Y : g.Y) : w₀ Y ≠ 0 := spin_ne_zero (V Y)
  have hsm (Y : g.Y) : ContDiffAt ℝ s
      (fun w : g.Y → Amb (d+1) => Compact.hat (w Y)) w₀ :=
    ((hat_contDiffAt (h0 Y)).comp w₀ (contDiff_apply ℝ (Amb (d+1)) Y).contDiffAt).of_le
      (by exact_mod_cast le_top)
  have hf (Y : g.Y) : ContDiffAt ℝ s
      (fun w : g.Y → Amb (d+1) => inner ℝ (m Y) (Compact.hat (w Y))) w₀ :=
    contDiffAt_const.inner ℝ (hsm Y)
  refine ⟨ContDiffAt.sum fun Y _ => hf Y, ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun Y _ => hf Y, sum_apply]
  have hterm (Y : g.Y) : iteratedFDeriv ℝ s
      (fun w : g.Y → Amb (d+1) => inner ℝ (m Y) (Compact.hat (w Y))) w₀ (dirs I v) =
      inner ℝ (m Y) (iteratedFDeriv ℝ s (Compact.hat (n := d+1)) (w₀ Y)
        fun j => dirs I v j Y) := by
    have h1 : (fun w : g.Y → Amb (d+1) => inner ℝ (m Y) (Compact.hat (w Y))) =
        innerSL ℝ (m Y) ∘ fun w => Compact.hat (w Y) := rfl
    rw [h1, (innerSL ℝ (m Y)).iteratedFDeriv_comp_left (hsm Y) le_rfl]
    have h2 : (fun w : g.Y → Amb (d+1) => Compact.hat (w Y)) =
        Compact.hat ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb (d+1)) Y) := rfl
    rw [h2, DriftWard.iterated_linear_precomp]
    · rfl
    · exact (hat_contDiffAt (h0 Y)).of_le (by exact_mod_cast le_top)
  set Y₀ := I ⟨0, hs⟩ with hY₀
  have hzero (Y : g.Y) (hY : Y ≠ Y₀) : iteratedFDeriv ℝ s
      (fun w : g.Y → Amb (d+1) => inner ℝ (m Y) (Compact.hat (w Y))) w₀ (dirs I v) = 0 := by
    rw [hterm, ContinuousMultilinearMap.map_coord_zero _ (⟨0, hs⟩ : Fin s), inner_zero_right]
    exact Pi.single_eq_of_ne hY _
  rw [Finset.sum_eq_single Y₀ (fun Y _ hY => hzero Y hY)
    (fun h => (h (Finset.mem_univ _)).elim), hterm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hm, one_mul]
  have hn : ‖w₀ Y₀‖ = 1 := mem_sphere_zero_iff_norm.1 (V Y₀).2
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (z.hat_le s hs9 _ hn)
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  simp only [dirs, Pi.single_apply]
  split_ifs
  · exact hv j
  · rw [norm_zero]
    exact zero_le_one

variable (D) in
/-- The logarithm of the history factor in the ambient coarse field. -/
@[expose] def logZ (q : Config g.X (d+1)) (w : g.Y → Amb (d+1)) : ℝ :=
  Real.log (normalizedExtension (D.Z ∘ splitState)
    (RegularData.packed (w, fun x => (q x : Amb (d+1)))))

theorem log_part (h : Regular D) {ac Ks Ch : ℝ} (hc : Controls D ac Ks Ch)
    (hs : 1 ≤ s) (hs9 : s ≤ 9) (hv : ∀ j, ‖v j‖ ≤ 1) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2 * D.tests.τ)) {q : Config g.X (d+1)} (hq : q ∈ chart D.tests.τ) :
    ContDiffAt ℝ s (logZ D q) (fun Y => (V Y : Amb (d+1))) ∧
      |iteratedFDeriv ℝ s (logZ D q) (fun Y => (V Y : Amb (d+1))) (dirs I v)| ≤ Ch := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  set a : (g.X ⊕ g.Y) → Amb (d+1) :=
    Sum.elim (fun x => (q x : Amb (d+1))) fun _ => 0 with ha
  set L : (g.Y → Amb (d+1)) →L[ℝ] ((g.X ⊕ g.Y) → Amb (d+1)) :=
    ContinuousLinearMap.pi (Sum.elim (fun _ => 0)
      fun Y => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb (d+1)) Y) with hL
  have hpack (w : g.Y → Amb (d+1)) :
      RegularData.packed (w, fun x => (q x : Amb (d+1))) = a + L w := by
    funext i
    cases i with
    | inl x => simp [RegularData.packed, ha, hL]
    | inr Y => simp [RegularData.packed, ha, hL]
  set O : Set ((g.X ⊕ g.Y) → Amb (d+1)) :=
    HistoryTrial.amb (chart D.tests.τ ×ˢ (chart (2 * D.tests.τ) : Set (Config g.Y (d+1))))
    with hO
  have hOo : IsOpen O := HistoryTrial.isOpen_amb
    ((isOpen_chart (R := g.fine) (n := d+1) D.tests.τ).prod
      (isOpen_chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)))
  set G : ((g.X ⊕ g.Y) → Amb (d+1)) → ℝ :=
    fun u => Real.log (normalizedExtension (D.Z ∘ splitState) u) with hG
  set r : Config (g.X ⊕ g.Y) (d+1) := joinState (q, V) with hr
  have hmem : a + L w₀ ∈ O := by
    rw [← hpack]
    have h1 : RegularData.packed (w₀, fun x => (q x : Amb (d+1))) =
        fun i => (r i : Amb (d+1)) := by
      funext i
      cases i <;> rfl
    rw [h1]
    exact chart_ambient_coe _ (show r ∈ splitState ⁻¹' (chart D.tests.τ ×ˢ
      (chart (2 * D.tests.τ) : Set (Config g.Y (d+1)))) from ⟨hq, hV⟩)
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) G O := by
    refine ContDiffOn.log h.smoothZ fun u hu => ?_
    obtain ⟨hu0, hum⟩ := hu
    rw [normalizedExtension_apply _ _ hu0]
    exact (h.positive _ hum).ne'
  have hfun : logZ D q = fun w => G (a + L w) := by
    funext w
    rw [logZ, hpack]
  have hGat : ContDiffAt ℝ s G (a + L w₀) :=
    (hGs.contDiffAt (hOo.mem_nhds hmem)).of_le (by exact_mod_cast le_top)
  refine ⟨hfun ▸ hGat.comp w₀ (contDiffAt_const.add L.contDiff.contDiffAt), ?_⟩
  rw [hfun, HistoryAffine.iteratedFDeriv_comp_affine hOo (hGs.of_le (by exact_mod_cast le_top))
    a L w₀ hmem]
  have hdir : (fun i => L (dirs I v i)) = fun j => Pi.single ((Sum.inr ∘ I) j) (v j) := by
    funext j i
    cases i with
    | inl x => simp [hL, dirs, Function.comp]
    | inr Y => simp [hL, dirs, Function.comp, Pi.single_apply]
  have hpt : a + L w₀ = fun i => (r i : Amb (d+1)) := by
    rw [← hpack]
    funext i
    cases i <;> rfl
  have hev : G =ᶠ[𝓝 (a + L w₀)]
      normalizedExtension ((fun r => Real.log (D.Z r)) ∘ splitState) := by
    filter_upwards [hOo.mem_nhds hmem] with u hu
    obtain ⟨hu0, -⟩ := hu
    rw [hG]
    simp only
    rw [normalizedExtension_apply _ _ hu0, normalizedExtension_apply _ _ hu0]
    rfl
  rw [hdir, (hev.iteratedFDeriv ℝ s).self_of_nhds, hpt]
  exact hc.history q hq V hV s hs hs9 I v hv

variable (D) in
/-- The extended half chord of one site as a function of the ambient coarse field. -/
@[expose] def chordU (q : Config g.X (d+1)) (x : g.X) (w : g.Y → Amb (d+1)) : ℝ :=
  1 - inner ℝ (q x : Amb (d+1))
    (normalizedExtension (fun V x => (D.centres V x : Amb (d+1))) w x)

theorem chordU_smooth (h : Regular D) (q : Config g.X (d+1)) (x : g.X) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2 * D.tests.τ)) (k : ℕ) :
    ContDiffAt ℝ k (chordU D q x) (fun Y => (V Y : Amb (d+1))) := by
  have hS := h.smoothS.contDiffAt ((isOpen_ambientChart (isOpen_chart
    (R := g.coarse) (n := d+1) (2 * D.tests.τ))).mem_nhds (chart_ambient_coe _ hV))
  have hSx := (contDiffAt_pi.1 hS x).of_le (m := k) (by exact_mod_cast le_top)
  exact contDiffAt_const.sub (contDiffAt_const.inner ℝ hSx)

theorem chordU_jet (h : Regular D) {ac Ks Ch : ℝ} (hc : Controls D ac Ks Ch)
    (q : Config g.X (d+1)) (x : g.X) {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ))
    {m : ℕ} (hm : 1 ≤ m) (hm9 : m ≤ 9) (J : Fin m → g.Y) (u : Fin m → Amb (d+1))
    (hu : ∀ j, ‖u j‖ ≤ 1) (j : Fin m) :
    |iteratedFDeriv ℝ m (chordU D q x) (fun Y => (V Y : Amb (d+1))) (dirs J u)| ≤
      Ks * decay g ac x (J j) := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  set S : (g.Y → Amb (d+1)) → Amb (d+1) :=
    normalizedExtension (fun W => (D.centres W x : Amb (d+1))) with hSdef
  have hSx : (fun w => normalizedExtension (fun V x => (D.centres V x : Amb (d+1))) w x) = S := by
    funext w
    simp only [hSdef, normalizedExtension]
    split_ifs <;> rfl
  have hS : ContDiffAt ℝ m S w₀ := by
    rw [← hSx]
    have h1 := h.smoothS.contDiffAt ((isOpen_ambientChart (isOpen_chart
      (R := g.coarse) (n := d+1) (2 * D.tests.τ))).mem_nhds (chart_ambient_coe _ hV))
    exact (contDiffAt_pi.1 h1 x).of_le (by exact_mod_cast le_top)
  have h1 : chordU D q x = (fun _ => (1 : ℝ)) - (innerSL ℝ (q x : Amb (d+1)) ∘ S) := by
    funext w
    rw [Pi.sub_apply, Function.comp_apply, ← hSx]
    rfl
  have h2 : ContDiffAt ℝ m (innerSL ℝ (q x : Amb (d+1)) ∘ S) w₀ :=
    (innerSL ℝ (q x : Amb (d+1))).contDiff.contDiffAt.comp w₀ hS
  rw [h1, iteratedFDeriv_sub_apply contDiffAt_const h2,
    iteratedFDeriv_const_of_ne (by omega : m ≠ 0),
    (innerSL ℝ (q x : Amb (d+1))).iteratedFDeriv_comp_left hS le_rfl]
  simp only [Pi.zero_apply, zero_sub, neg_apply, abs_neg,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, innerSL_apply_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [show ‖(q x : Amb (d+1))‖ = 1 from mem_sphere_zero_iff_norm.1 (q x).2, one_mul]
  exact hc.centres V hV x m hm hm9 J u hu j

/-- The wall and penalty of one site. -/
theorem site_part (h : Regular D) {ac Ks Ch : ℝ} (hc : Controls D ac Ks Ch)
    (z : Sizes d D.tests D.penCut) (hs : 1 ≤ s) (hs9 : s ≤ 9) (hv : ∀ j, ‖v j‖ ≤ 1)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ)) (q : Config g.X (d+1)) (x : g.X)
    (h0 : 0 ≤ chordU D q x fun Y => (V Y : Amb (d+1)))
    (h2 : chordU D q x (fun Y => (V Y : Amb (d+1))) < 2 * D.tests.σ ^ 2) :
    ContDiffAt ℝ s (fun w => D.b * penExtension D.tests D.penCut (chordU D q x w) +
        D.tests.wall (chordU D q x w)) (fun Y => (V Y : Amb (d+1))) ∧
      |iteratedFDeriv ℝ s (fun w => D.b * penExtension D.tests D.penCut (chordU D q x w) +
        D.tests.wall (chordU D q x w)) (fun Y => (V Y : Amb (d+1))) (dirs I v)| ≤
        partCount * (1 + Ks) ^ 9 * (z.wallC + z.penC) * D.b *
          (1 + D.tests.wall (chordU D q x fun Y => (V Y : Amb (d+1)))) ^ (s + 1) *
          decay g ac x (I ⟨0, hs⟩) := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  set t₀ := chordU D q x w₀ with ht₀
  have hF := wallFacts h.valid
  have hk : 0 < D.tests.kpen * D.tests.δ :=
    mul_pos h.valid.2.1 h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set Ψ : ℝ → ℝ := fun t => D.b * penExtension D.tests D.penCut t + D.tests.wall t with hΨ
  have hpen : ContDiffAt ℝ s (penExtension D.tests D.penCut) t₀ :=
    (penExtension_contDiff hk D.penCut).contDiffAt.of_le (by exact_mod_cast le_top)
  have hwall : ContDiffAt ℝ s D.tests.wall t₀ :=
    (wall_contDiffAt hF h2).of_le (by exact_mod_cast le_top)
  have hΨs : ContDiffAt ℝ s Ψ t₀ := (contDiffAt_const.mul hpen).add hwall
  have hu : ContDiffAt ℝ s (chordU D q x) w₀ := chordU_smooth h q x hV s
  refine ⟨by exact ContDiffAt.comp (g := Ψ) (f := chordU D q x) w₀ hΨs hu, ?_⟩
  set w := 1 + D.tests.wall t₀ with hw
  have hw1 : 1 ≤ w := by
    have h1 : 0 ≤ D.tests.wall t₀ := by
      have h3 := wallAt_nonneg h.valid t₀
      rwa [wallAt, ite_eq_left h2] at h3
    rw [hw]
    linarith
  have hb := hc.b_one
  have hΨj (j : ℕ) (hj : 1 ≤ j) (hjs : j ≤ s) :
      |iteratedDeriv j Ψ t₀| ≤ (z.wallC + z.penC) * D.b * w ^ (s + 1) := by
    have hpj : ContDiffAt ℝ j (penExtension D.tests D.penCut) t₀ :=
      hpen.of_le (by exact_mod_cast hjs)
    have hwj : ContDiffAt ℝ j D.tests.wall t₀ := hwall.of_le (by exact_mod_cast hjs)
    have h3 : iteratedDeriv j Ψ t₀ =
        D.b * iteratedDeriv j (penExtension D.tests D.penCut) t₀ +
          iteratedDeriv j D.tests.wall t₀ := by
      have h4 : Ψ = (fun t => D.b * penExtension D.tests D.penCut t) + D.tests.wall := rfl
      rw [h4, iteratedDeriv_add (contDiffAt_const.mul hpj) hwj, iteratedDeriv_const_mul_field]
    have h5 : |iteratedDeriv j (penExtension D.tests D.penCut) t₀| ≤ z.penC := by
      have h6 := z.pen_le j (hjs.trans hs9) t₀ ⟨h0, h2.le⟩
      rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h6
    have h7 := z.wall_le j hj (hjs.trans hs9) t₀ h0 h2
    have h8 : w ^ (j + 1) ≤ w ^ (s + 1) := pow_le_pow_right₀ hw1 (by omega)
    have h9 : 1 ≤ w ^ (s + 1) := one_le_pow₀ hw1
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hb)]
    have h10 : D.b * |iteratedDeriv j (penExtension D.tests D.penCut) t₀| ≤
        z.penC * D.b * w ^ (s + 1) := by
      rw [mul_comm z.penC]
      exact (mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hb)).trans
        (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hb) z.penC_nonneg) h9)
    have h11 : |iteratedDeriv j D.tests.wall t₀| ≤ z.wallC * D.b * w ^ (s + 1) := by
      refine h7.trans (mul_le_mul (le_mul_of_one_le_right z.wallC_nonneg hb) h8
        (pow_nonneg (zero_le_one.trans hw1) _)
        (mul_nonneg z.wallC_nonneg (zero_le_one.trans hb)))
    linarith only [h10, h11]
  have hterm (c : OrderedFinpartition s) :
      |iteratedDeriv c.length Ψ t₀ * ∏ m, iteratedFDeriv ℝ (c.partSize m) (chordU D q x) w₀
        (dirs I v ∘ c.emb m)| ≤
        (1 + Ks) ^ 9 * (z.wallC + z.penC) * D.b * w ^ (s + 1) * decay g ac x (I ⟨0, hs⟩) := by
    have : NeZero s := ⟨by omega⟩
    set m₀ := c.index ⟨0, hs⟩ with hm₀
    have hlen : 1 ≤ c.length := Nat.one_le_iff_ne_zero.2 fun h0 => by
      have := m₀.isLt
      omega
    have hsize (m : Fin c.length) : c.partSize m ≤ 9 := (c.partSize_le m).trans hs9
    have hpart (m : Fin c.length) (j : Fin (c.partSize m)) :
        |iteratedFDeriv ℝ (c.partSize m) (chordU D q x) w₀ (dirs I v ∘ c.emb m)| ≤
          Ks * decay g ac x (I (c.emb m j)) :=
      chordU_jet h hc q x hV (c.partSize_pos m) (hsize m) (I ∘ c.emb m) (v ∘ c.emb m)
        (fun _ => hv _) j
    have hprod : |∏ m, iteratedFDeriv ℝ (c.partSize m) (chordU D q x) w₀
        (dirs I v ∘ c.emb m)| ≤ (1 + Ks) ^ 9 * decay g ac x (I ⟨0, hs⟩) := by
      rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m₀)]
      have h3 := hpart m₀ (c.invEmbedding ⟨0, hs⟩)
      rw [c.emb_invEmbedding] at h3
      have h4 : ∏ m ∈ Finset.univ.erase m₀, |iteratedFDeriv ℝ (c.partSize m) (chordU D q x) w₀
          (dirs I v ∘ c.emb m)| ≤ (1 + Ks) ^ (c.length - 1) := by
        refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun m _ => ?_).trans_eq
          (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin])
        refine (hpart m ⟨0, c.partSize_pos m⟩).trans ?_
        exact (mul_le_of_le_one_right hc.Ks_nonneg (decay_le_one hc.ac_nonneg _ _)).trans
          (by linarith)
      have h5 : Ks * (1 + Ks) ^ (c.length - 1) ≤ (1 + Ks) ^ 9 := by
        have h6 : (1 : ℝ) ≤ 1 + Ks := by linarith [hc.Ks_nonneg]
        refine (mul_le_mul_of_nonneg_right (show Ks ≤ 1 + Ks by linarith)
          (pow_nonneg (zero_le_one.trans h6) _)).trans ?_
        rw [← pow_succ']
        exact pow_le_pow_right₀ h6 (by have := c.length_le; omega)
      refine (mul_le_mul h3 h4 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg hc.Ks_nonneg (decay_pos _ _ _).le)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right h5 (decay_pos _ _ _).le
    rw [abs_mul]
    refine (mul_le_mul (hΨj c.length hlen c.length_le) hprod (abs_nonneg _)
      (mul_nonneg (mul_nonneg (add_nonneg z.wallC_nonneg z.penC_nonneg)
        (zero_le_one.trans hb)) (pow_nonneg (zero_le_one.trans hw1) _))).trans_eq (by ring)
  rw [show (fun w => D.b * penExtension D.tests D.penCut (chordU D q x w) +
      D.tests.wall (chordU D q x w)) = fun w => Ψ (chordU D q x w) from rfl,
    iteratedFDeriv_scalar_comp (Ψ := Ψ) (u := chordU D q x) (x := w₀) hΨs hu]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : 0 ≤ (1 + Ks) ^ 9 * (z.wallC + z.penC) * D.b * w ^ (s + 1) *
      decay g ac x (I ⟨0, hs⟩) := by
    have := hc.Ks_nonneg
    have := z.wallC_nonneg
    have := z.penC_nonneg
    have := zero_le_one.trans hb
    have := zero_le_one.trans hw1
    have := (decay_pos (g := g) ac x (I ⟨0, hs⟩)).le
    positivity
  exact (mul_le_mul_of_nonneg_right (card_le_partCount hs9) h3).trans_eq (by ring)

end Parts

/-! ## The integrand near a coarse spin field -/

variable (D) in
/-- The difference between a fine spin and the centre, in the ambient coarse field. -/
@[expose] def diffA (q : Config g.X (d+1)) (y : g.X) (w : g.Y → Amb (d+1)) : Amb (d+1) :=
  (q y : Amb (d+1)) - normalizedExtension (fun V x => (D.centres V x : Amb (d+1))) w y

variable (D) in
/-- The unit vector of the block mean. -/
@[expose] def meanDir (q : Config g.X (d+1)) (Y : g.Y) : Amb (d+1) :=
  Compact.hat (g.mean D.φ q Y)

variable (D) in
/-- The incoming energy and the noise energy. -/
@[expose] def smoothEnergy (q : Config g.X (d+1)) (w : g.Y → Amb (d+1)) : ℝ :=
  D.incoming.U q + ∑ Y, ((1 + ‖meanDir D q Y‖ ^ 2) / 2 -
    inner ℝ (meanDir D q Y) (Compact.hat (w Y)))

variable (D) in
/-- The history factor in the ambient coarse field. -/
@[expose] def partZ (q : Config g.X (d+1)) (w : g.Y → Amb (d+1)) : ℝ :=
  normalizedExtension (D.Z ∘ splitState)
    (RegularData.packed (w, fun x => (q x : Amb (d+1))))

variable (D) in
/-- The explicit form of the integrand. -/
@[expose] def formula (q : Config g.X (d+1)) (w : g.Y → Amb (d+1)) : ℝ :=
  Real.exp (-D.b * (smoothEnergy D q w +
      D.tests.ζ * ∑ y, D.tests.B (D.tests.kpen * D.tests.δ) ‖diffA D q y w‖)) *
    partZ D q w * ∏ y, D.tests.ξ ‖diffA D q y w‖

theorem eventually_ambient (V : Config g.Y (d+1)) (hV : V ∈ chart (2 * D.tests.τ)) :
    ∀ᶠ w in 𝓝 (fun Y => (V Y : Amb (d+1))),
      w ∈ ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) :=
  (isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := d+1)
    (2 * D.tests.τ))).mem_nhds (chart_ambient_coe _ hV)

theorem centreA (w : g.Y → Amb (d+1)) (hw : ∀ Y, w Y ≠ 0) (y : g.X) :
    normalizedExtension (fun V x => (D.centres V x : Amb (d+1))) w y =
      (D.centres (fun Y => unitSpin (w Y) (hw Y)) y : Amb (d+1)) := by
  rw [normalizedExtension_apply _ _ hw]

theorem partZ_eq (w : g.Y → Amb (d+1)) (hw : ∀ Y, w Y ≠ 0) (q : Config g.X (d+1)) :
    partZ D q w = D.Z (q, fun Y => unitSpin (w Y) (hw Y)) := by
  have hnz : ∀ i, RegularData.packed (w, fun x => (q x : Amb (d+1))) i ≠ 0 := by
    intro i
    cases i with
    | inl x => exact spin_ne_zero (q x)
    | inr Y => exact hw Y
  rw [partZ, normalizedExtension_apply _ _ hnz, Function.comp_apply]
  congr 1
  refine Prod.ext (funext fun x => ?_) rfl
  exact Subtype.ext (hat_coe (q x))

theorem smoothEnergy_eq (w : g.Y → Amb (d+1)) (hw : ∀ Y, w Y ≠ 0) (q : Config g.X (d+1)) :
    smoothEnergy D q w =
      D.incoming.U q + g.Wzero D.φ q (fun Y => unitSpin (w Y) (hw Y)) := by
  unfold smoothEnergy Grid.Wzero
  congr 1
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h1 : ((unitSpin (w Y) (hw Y) : Sph (d+1)) : Amb (d+1)) = Compact.hat (w Y) := rfl
  have h2 : ‖Compact.hat (w Y)‖ = 1 := by
    rw [← h1]
    exact mem_sphere_zero_iff_norm.1 (unitSpin (w Y) (hw Y)).2
  rw [Grid.noiseChord, h1, norm_sub_sq_real, h2, real_inner_comm]
  unfold meanDir
  ring

theorem kernel_formula (h : Regular D) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2 * D.tests.τ)) {q : Config g.X (d+1)} (hq : q ∈ chart D.tests.τ) :
    (fun w => h.kernel (w, fun x => (q x : Amb (d+1))))
      =ᶠ[𝓝 fun Y => (V Y : Amb (d+1))] formula D q := by
  filter_upwards [eventually_ambient V hV] with w hw
  obtain ⟨hw0, -⟩ := hw
  rw [h.kernel_spin w hw0 q, indicator_of_mem hq]
  have h1 (y : g.X) : residualChord q (D.centres fun Y => unitSpin (w Y) (hw0 Y)) y =
      ‖diffA D q y w‖ := by
    rw [residualChord, diffA, centreA w hw0]
  unfold formula Grid.regularIntegrand Tests.Dres
  rw [smoothEnergy_eq w hw0, partZ_eq w hw0]
  simp only [h1]

theorem diffA_smooth (h : Regular D) (q : Config g.X (d+1)) (y : g.X) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2 * D.tests.τ)) (k : ℕ) :
    ContDiffAt ℝ k (diffA D q y) (fun Y => (V Y : Amb (d+1))) := by
  have hS := h.smoothS.contDiffAt ((isOpen_ambientChart (isOpen_chart
    (R := g.coarse) (n := d+1) (2 * D.tests.τ))).mem_nhds (chart_ambient_coe _ hV))
  exact contDiffAt_const.sub ((contDiffAt_pi.1 hS y).of_le (by exact_mod_cast le_top))

theorem smoothEnergy_smooth (q : Config g.X (d+1)) (V : Config g.Y (d+1)) (k : ℕ) :
    ContDiffAt ℝ k (smoothEnergy D q) (fun Y => (V Y : Amb (d+1))) := by
  refine contDiffAt_const.add (ContDiffAt.sum fun Y _ => contDiffAt_const.sub
    (contDiffAt_const.inner ℝ ?_))
  have h1 := (hat_contDiffAt (spin_ne_zero (V Y))).comp (fun Y => (V Y : Amb (d+1)))
    (contDiff_apply ℝ (Amb (d+1)) Y).contDiffAt
  exact h1.of_le (by exact_mod_cast le_top)

theorem partZ_smooth (h : Regular D) {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ))
    {q : Config g.X (d+1)} (hq : q ∈ chart D.tests.τ) (k : ℕ) :
    ContDiffAt ℝ k (partZ D q) (fun Y => (V Y : Amb (d+1))) := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  have hmem : RegularData.packed (w₀, fun x => (q x : Amb (d+1))) ∈
      HistoryTrial.amb (chart D.tests.τ ×ˢ (chart (2 * D.tests.τ) : Set (Config g.Y (d+1)))) := by
    have h1 : RegularData.packed (w₀, fun x => (q x : Amb (d+1))) =
        fun i => (joinState (q, V) i : Amb (d+1)) := by
      funext i
      cases i <;> rfl
    rw [h1]
    exact chart_ambient_coe _ (show joinState (q, V) ∈ splitState ⁻¹' (chart D.tests.τ ×ˢ
      (chart (2 * D.tests.τ) : Set (Config g.Y (d+1)))) from ⟨hq, hV⟩)
  have hOo := HistoryTrial.isOpen_amb ((isOpen_chart (R := g.fine) (n := d+1) D.tests.τ).prod
    (isOpen_chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)))
  have hat := h.smoothZ.contDiffAt (hOo.mem_nhds hmem)
  have hp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : g.Y → Amb (d+1) => RegularData.packed (w, fun x => (q x : Amb (d+1)))) w₀ :=
    (RegularData.packed_smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  exact (hat.comp w₀ hp).of_le (by exact_mod_cast le_top)

theorem formula_flat (h : Regular D) {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ))
    {q : Config g.X (d+1)} (hq : q ∈ chart D.tests.τ) {x : g.X}
    (hx : 2 * D.tests.σ ≤ ‖diffA D q x fun Y => (V Y : Amb (d+1))‖) (k : ℕ) :
    iteratedFDeriv ℝ k (formula D q) (fun Y => (V Y : Amb (d+1))) = 0 := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  have hσ : 0 < D.tests.σ := h.valid.2.2.2.2.2.2.2.2.2.2.1
  have hk : 0 < D.tests.kpen * D.tests.δ :=
    mul_pos h.valid.2.1 h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set Ξ : Amb (d+1) → ℝ := fun z => D.tests.ξ ‖z‖ with hΞ
  have hΞs : ContDiff ℝ (⊤ : ℕ∞) Ξ := CompactPass.wall_norm_smooth D.tests h.valid (d+1)
  have hΞ0 (z : Amb (d+1)) (hz : 2 * D.tests.σ < ‖z‖) : Ξ z = 0 := by
    have h1 : ¬ ‖z‖ ^ 2 / 2 < 2 * D.tests.σ ^ 2 := by
      have := pow_lt_pow_left₀ hz (by positivity) two_ne_zero
      nlinarith only [this]
    simp only [hΞ, Tests.ξ, ite_eq_right h1]
  have hΞd (y : g.X) : ContDiffAt ℝ k (fun w => Ξ (diffA D q y w)) w₀ :=
    (hΞs.contDiffAt.of_le (by exact_mod_cast le_top)).comp w₀ (diffA_smooth h q y hV k)
  have hpen (y : g.X) : ContDiffAt ℝ k
      (fun w => D.tests.B (D.tests.kpen * D.tests.δ) ‖diffA D q y w‖) w₀ :=
    ((CompactPass.penalty_norm_smooth D.tests hk (d+1)).contDiffAt.of_le
      (by exact_mod_cast le_top)).comp w₀ (diffA_smooth h q y hV k)
  set G : (g.Y → Amb (d+1)) → ℝ := fun w =>
    Real.exp (-D.b * (smoothEnergy D q w +
      D.tests.ζ * ∑ y, D.tests.B (D.tests.kpen * D.tests.δ) ‖diffA D q y w‖)) *
    partZ D q w * ∏ y ∈ Finset.univ.erase x, Ξ (diffA D q y w) with hG
  have hGs : ContDiffAt ℝ k G w₀ :=
    (((contDiffAt_const.mul ((smoothEnergy_smooth q V k).add
      (contDiffAt_const.mul (ContDiffAt.sum fun y _ => hpen y)))).exp).mul
      (partZ_smooth h hV hq k)).mul (contDiffAt_prod fun y _ => hΞd y)
  have he : formula D q = fun w => G w * Ξ (diffA D q x w) := by
    funext w
    simp only [formula, hG, hΞ]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ x)]
    ring
  rw [he]
  refine iteratedFDeriv_mul_flat hGs (hΞd x) fun j hj => ?_
  refine iteratedFDeriv_comp_flat (hΞs.contDiffAt.of_le (by exact_mod_cast le_top))
    (diffA_smooth h q x hV j) fun i _ => ?_
  exact iteratedFDeriv_eq_zero_of_outside hΞs (by positivity : (2 * D.tests.σ) ≠ 0) hΞ0 i hx

/-! ## The exponent on the support -/

variable (D) in
/-- The logarithm of the integrand on the support. -/
@[expose] def exponent (q : Config g.X (d+1)) (w : g.Y → Amb (d+1)) : ℝ :=
  -D.b * smoothEnergy D q w + logZ D q w -
    ∑ y, (D.b * penExtension D.tests D.penCut (chordU D q y w) +
      D.tests.wall (chordU D q y w))

theorem chordU_eq (w : g.Y → Amb (d+1)) (hw : ∀ Y, w Y ≠ 0) (q : Config g.X (d+1))
    (y : g.X) : chordU D q y w = ‖diffA D q y w‖ ^ 2 / 2 := by
  rw [chordU, diffA, centreA w hw, norm_sub_sq_real,
    show ‖(q y : Amb (d+1))‖ = 1 from mem_sphere_zero_iff_norm.1 (q y).2,
    show ‖(D.centres (fun Y => unitSpin (w Y) (hw Y)) y : Amb (d+1))‖ = 1 from
      mem_sphere_zero_iff_norm.1 (D.centres _ y).2]
  ring

theorem formula_exp (h : Regular D) {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ))
    {q : Config g.X (d+1)} (hq : q ∈ chart D.tests.τ)
    (hin : ∀ y, chordU D q y (fun Y => (V Y : Amb (d+1))) < 2 * D.tests.σ ^ 2) :
    formula D q =ᶠ[𝓝 fun Y => (V Y : Amb (d+1))] fun w => Real.exp (exponent D q w) := by
  have hk : 0 < D.tests.kpen * D.tests.δ :=
    mul_pos h.valid.2.1 h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hev : ∀ᶠ w in 𝓝 (fun Y => (V Y : Amb (d+1))),
      ∀ y, chordU D q y w < 2 * D.tests.σ ^ 2 :=
    eventually_all.2 fun y =>
      (chordU_smooth h q y hV 0).continuousAt.eventually_lt continuousAt_const (hin y)
  filter_upwards [eventually_ambient V hV, hev] with w hw hlt
  obtain ⟨hw0, hwc⟩ := hw
  have hZ : 0 < partZ D q w := by
    rw [partZ_eq w hw0]
    exact h.positive _ ⟨hq, hwc⟩
  have h0 (y : g.X) : 0 ≤ chordU D q y w := by
    rw [chordU_eq w hw0]
    positivity
  have hsq (y : g.X) : Real.sqrt (2 * chordU D q y w) = ‖diffA D q y w‖ := by
    rw [chordU_eq w hw0, show 2 * (‖diffA D q y w‖ ^ 2 / 2) = ‖diffA D q y w‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  have hpen (y : g.X) : penExtension D.tests D.penCut (chordU D q y w) =
      D.tests.ζ * D.tests.B (D.tests.kpen * D.tests.δ) ‖diffA D q y w‖ := by
    rw [DiskCovariance.penExtension_eq hk D.penCut (h0 y) (hlt y).le, hsq]
  have hξ (y : g.X) : D.tests.ξ ‖diffA D q y w‖ =
      Real.exp (-D.tests.wall (chordU D q y w)) := by
    have h1 := hlt y
    rw [chordU_eq w hw0] at h1 ⊢
    rw [Tests.ξ, ite_eq_left h1]
  have hl : logZ D q w = Real.log (partZ D q w) := rfl
  unfold formula exponent
  simp only [hξ, hpen]
  rw [← Real.exp_sum, hl]
  conv_lhs => rw [show partZ D q w = Real.exp (Real.log (partZ D q w)) from
    (Real.exp_log hZ).symm]
  simp only [← Real.exp_add]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
  ring

/-- One derivative of the exponent. -/
theorem exponent_jet (h : Regular D) {ac Ks Ch : ℝ} (hc : Controls D ac Ks Ch)
    (z : Sizes d D.tests D.penCut) {s : ℕ} (hs : 1 ≤ s) (hs9 : s ≤ 9) (I : Fin s → g.Y)
    (v : Fin s → Amb (d+1)) (hv : ∀ j, ‖v j‖ ≤ 1) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2 * D.tests.τ)) {q : Config g.X (d+1)} (hq : q ∈ chart D.tests.τ)
    (hin : ∀ y, chordU D q y (fun Y => (V Y : Amb (d+1))) < 2 * D.tests.σ ^ 2)
    (hin0 : ∀ y, 0 ≤ chordU D q y (fun Y => (V Y : Amb (d+1))))
    (hmean : ∀ Y, ‖meanDir D q Y‖ = 1) :
    ContDiffAt ℝ s (exponent D q) (fun Y => (V Y : Amb (d+1))) ∧
      |iteratedFDeriv ℝ s (exponent D q) (fun Y => (V Y : Amb (d+1))) (dirs I v)| ≤
        blockC z Ks Ch * D.b * (1 + ∑ y, decay g ac y (I ⟨0, hs⟩) *
          (1 + D.tests.wall (chordU D q y fun Y => (V Y : Amb (d+1)))) ^ (s + 1)) := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  have hs0 : s ≠ 0 := by omega
  have hb := hc.b_one
  obtain ⟨hA, hAb⟩ := noise_part I v z hs hs9 hv V (meanDir D q) hmean
  obtain ⟨hL, hLb⟩ := log_part I v h hc hs hs9 hv hV hq
  have hsite (y : g.X) := site_part I v h hc z hs hs9 hv hV q y (hin0 y) (hin y)
  rw [← hw₀] at hA hAb hL hLb hsite
  set A : (g.Y → Amb (d+1)) → ℝ :=
    fun w => ∑ Y, inner ℝ (meanDir D q Y) (Compact.hat (w Y)) with hAdef
  set S : g.X → (g.Y → Amb (d+1)) → ℝ := fun y w =>
    D.b * penExtension D.tests D.penCut (chordU D q y w) + D.tests.wall (chordU D q y w)
    with hSdef
  set c₀ : ℝ := -D.b * (D.incoming.U q + ∑ Y : g.Y, (1 + ‖meanDir D q Y‖ ^ 2) / 2) with hc₀
  have he : exponent D q =
      fun w => ((c₀ + D.b • A w) + logZ D q w) - ∑ y, S y w := by
    funext w
    simp only [exponent, smoothEnergy, hc₀, hAdef, hSdef, smul_eq_mul, Finset.sum_sub_distrib]
    ring
  have hbA : ContDiffAt ℝ s (fun w => D.b • A w) w₀ := hA.const_smul D.b
  have h1 : ContDiffAt ℝ s (fun w => c₀ + D.b • A w) w₀ := contDiffAt_const.add hbA
  have h2 : ContDiffAt ℝ s (fun w => (c₀ + D.b • A w) + logZ D q w) w₀ := h1.add hL
  have h3 : ContDiffAt ℝ s (fun w => ∑ y, S y w) w₀ := ContDiffAt.sum fun y _ => (hsite y).1
  refine ⟨he ▸ h2.sub h3, ?_⟩
  have hsplit : iteratedFDeriv ℝ s (exponent D q) w₀ =
      D.b • iteratedFDeriv ℝ s A w₀ + iteratedFDeriv ℝ s (logZ D q) w₀ -
        ∑ y, iteratedFDeriv ℝ s (S y) w₀ := by
    have e1 : iteratedFDeriv ℝ s (fun w => c₀ + D.b • A w) w₀ =
        D.b • iteratedFDeriv ℝ s A w₀ := by
      have e0 : (fun w => c₀ + D.b • A w) =
          (fun _ : g.Y → Amb (d+1) => c₀) + fun w => D.b • A w := rfl
      rw [e0, iteratedFDeriv_add_apply contDiffAt_const hbA, iteratedFDeriv_const_of_ne hs0,
        Pi.zero_apply, zero_add, iteratedFDeriv_const_smul_apply' hA]
    have e2 : iteratedFDeriv ℝ s (fun w => (c₀ + D.b • A w) + logZ D q w) w₀ =
        D.b • iteratedFDeriv ℝ s A w₀ + iteratedFDeriv ℝ s (logZ D q) w₀ := by
      rw [← e1]
      exact iteratedFDeriv_add_apply h1 hL
    have e3 : iteratedFDeriv ℝ s (fun w => ∑ y, S y w) w₀ =
        ∑ y, iteratedFDeriv ℝ s (S y) w₀ :=
      iteratedFDeriv_fun_sum_apply fun y _ => (hsite y).1
    rw [he, ← e2, ← e3]
    exact iteratedFDeriv_sub_apply h2 h3
  rw [hsplit]
  simp only [sub_apply, add_apply, smul_apply, sum_apply, smul_eq_mul]
  set P := partCount * (1 + Ks) ^ 9 * (z.wallC + z.penC) with hP
  set T := ∑ y, decay g ac y (I ⟨0, hs⟩) *
    (1 + D.tests.wall (chordU D q y w₀)) ^ (s + 1) with hT
  have hP0 : 0 ≤ P := by
    have := partCount_nonneg
    have := hc.Ks_nonneg
    have := z.wallC_nonneg
    have := z.penC_nonneg
    positivity
  have hT0 : 0 ≤ T := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg (decay_pos _ _ _).le (pow_nonneg ?_ _)
    have h4 := wallAt_nonneg h.valid (chordU D q y w₀)
    rw [wallAt, ite_eq_left (hin y)] at h4
    linarith
  have hsum : |∑ y, iteratedFDeriv ℝ s (S y) w₀ (dirs I v)| ≤ P * D.b * T := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ((hsite y).2).trans_eq ?_
    rw [hP]
    ring
  have hA' : |D.b * iteratedFDeriv ℝ s A w₀ (dirs I v)| ≤ D.b * z.hatC := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hb)]
    exact mul_le_mul_of_nonneg_left hAb (zero_le_one.trans hb)
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hA' hLb)) hsum)).trans ?_
  have hCh : Ch ≤ D.b * Ch := le_mul_of_one_le_left hc.Ch_nonneg hb
  have h5 : 0 ≤ D.b * (z.hatC + Ch + 1) * T := by
    have := z.hatC_nonneg
    have := hc.Ch_nonneg
    have := zero_le_one.trans hb
    positivity
  have h6 : 0 ≤ D.b * (P + 1) := mul_nonneg (zero_le_one.trans hb) (by linarith)
  rw [blockC, ← hP]
  nlinarith only [hCh, h5, h6]

/-! ## The bound for the integrand -/

theorem jetC_nonneg {t : Tests} {χ : PassProfile (2*t.σ^2) (4*t.σ^2)} (z : Sizes d t χ)
    {Ks Ch R : ℝ} (hKs : 0 ≤ Ks) (hCh : 0 ≤ Ch) (hR : 0 ≤ R) : 0 ≤ jetC z Ks Ch R := by
  have := partCount_nonneg
  have := z.hatC_nonneg
  have := z.wallC_nonneg
  have := z.penC_nonneg
  unfold jetC blockC
  positivity

theorem cutIntegrand_nonneg (h : Regular D) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2 * D.tests.τ)) (q : Config g.X (d+1)) : 0 ≤ cutIntegrand D V q := by
  refine indicator_nonneg (fun q hq => ?_) q
  unfold Grid.regularIntegrand
  refine mul_nonneg (mul_nonneg (Real.exp_nonneg _) (h.positive (q, V) ⟨hq, hV⟩).le)
    (Finset.prod_nonneg fun y _ => ?_)
  unfold Tests.ξ
  split_ifs <;> positivity

/-- The scale at which the powers of the wall factors are summed. -/
private theorem scaled_sum {ι : Type*} [Fintype ι] (ρ e w : ι → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (heρ : ∀ x, e x ≤ ρ x) (hw : ∀ x, 0 ≤ w x) {R lam : ℝ} (hR : ∑ x, ρ x ≤ R)
    (hlam : 1 ≤ lam) (hpow : lam ^ 20 = 1 + ∑ x, ρ x * w x ^ 20) {p : ℕ} (hp : p ≤ 20) :
    1 + ∑ x, e x * w x ^ p ≤ (R + 2) * lam ^ p := by
  have hl0 : 0 < lam := zero_lt_one.trans_le hlam
  have hlp : 1 ≤ lam ^ p := one_le_pow₀ hlam
  have h1 : ∑ x, e x * w x ^ p ≤
      lam ^ p * (∑ x, ρ x + (∑ x, ρ x * w x ^ 20) / lam ^ 20) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    refine (mul_le_mul (heρ x) (pow_le_scaled (hw x) hl0 hp) (pow_nonneg (hw x) _)
      (hρ x)).trans_eq ?_
    rw [div_pow]
    ring
  have h2 : (∑ x, ρ x * w x ^ 20) / lam ^ 20 ≤ 1 := by
    rw [div_le_one (pow_pos hl0 _), hpow]
    linarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add hR h2) (pow_nonneg hl0.le p))
  nlinarith only [h3, hlp]

theorem one_le_blockC {t : Tests} {χ : PassProfile (2*t.σ^2) (4*t.σ^2)} (z : Sizes d t χ)
    {Ks Ch : ℝ} (hKs : 0 ≤ Ks) (hCh : 0 ≤ Ch) : 1 ≤ blockC z Ks Ch := by
  have h1 : 0 ≤ partCount * (1 + Ks) ^ 9 * (z.wallC + z.penC) :=
    mul_nonneg (mul_nonneg partCount_nonneg (pow_nonneg (by linarith) _))
      (add_nonneg z.wallC_nonneg z.penC_nonneg)
  have h2 := z.hatC_nonneg
  unfold blockC
  linarith

/-- The derivatives of an exponential from bounds for the derivatives of the exponent. -/
theorem exp_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ} {x : E}
    {k : ℕ} (hk : k ≤ 9) (hH : ContDiffAt ℝ k H x) (dir : Fin k → E) {M lam Φ : ℝ}
    (hM : 1 ≤ M) (hlam : 1 ≤ lam) (hlam20 : lam ^ 20 = Φ)
    (hpart : ∀ (c : OrderedFinpartition k) (m : Fin c.length),
      |iteratedFDeriv ℝ (c.partSize m) H x (dir ∘ c.emb m)| ≤ M * lam ^ (c.partSize m + 1)) :
    |iteratedFDeriv ℝ k (fun y => Real.exp (H y)) x dir| ≤
      partCount * M ^ k * (Real.exp (H x) * Φ) := by
  have hΦ0 : 0 ≤ Φ := hlam20 ▸ pow_nonneg (zero_le_one.trans hlam) _
  have h0 : 0 ≤ M ^ k * (Real.exp (H x) * Φ) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (mul_nonneg (Real.exp_nonneg _) hΦ0)
  have hterm (c : OrderedFinpartition k) :
      |iteratedDeriv c.length Real.exp (H x) *
        ∏ m, iteratedFDeriv ℝ (c.partSize m) H x (dir ∘ c.emb m)| ≤
        M ^ k * (Real.exp (H x) * Φ) := by
    have hsizes : ∑ m, c.partSize m = k := by
      have hbij : Function.Bijective
          (fun p : Σ m, Fin (c.partSize m) => c.emb p.1 p.2) :=
        ⟨c.emb_injective, fun j => ⟨⟨c.index j, c.invEmbedding j⟩, c.emb_invEmbedding j⟩⟩
      have h1 := Fintype.card_of_bijective hbij
      simpa only [Fintype.card_sigma, Fintype.card_fin] using h1
    have hprod : |∏ m, iteratedFDeriv ℝ (c.partSize m) H x (dir ∘ c.emb m)| ≤ M ^ k * Φ := by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun m _ => hpart c m).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hsizes, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have h2 : lam ^ (k + c.length) ≤ Φ := by
        rw [← hlam20]
        have := c.length_le
        exact pow_le_pow_right₀ hlam (by omega)
      exact mul_le_mul (pow_le_pow_right₀ hM c.length_le) h2
        (pow_nonneg (zero_le_one.trans hlam) _) (pow_nonneg (zero_le_one.trans hM) _)
    rw [abs_mul, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)).trans_eq (by ring)
  rw [iteratedFDeriv_scalar_comp (Ψ := Real.exp) (u := H) (x := x)
    Real.contDiff_exp.contDiffAt hH]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_le_partCount hk) h0

theorem exponent_smooth (h : Regular D) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2 * D.tests.τ)) {q : Config g.X (d+1)} (hq : q ∈ chart D.tests.τ)
    (hin : ∀ y, chordU D q y (fun Y => (V Y : Amb (d+1))) < 2 * D.tests.σ ^ 2) (k : ℕ) :
    ContDiffAt ℝ k (exponent D q) (fun Y => (V Y : Amb (d+1))) := by
  have hZ : partZ D q (fun Y => (V Y : Amb (d+1))) ≠ 0 := by
    have h0 : ∀ Y, (V Y : Amb (d+1)) ≠ 0 := fun Y => spin_ne_zero (V Y)
    have h1 : (fun Y => unitSpin ((V Y : Amb (d+1))) (h0 Y)) = V := by
      funext Y
      exact Subtype.ext (hat_coe (V Y))
    rw [partZ_eq _ h0, h1]
    exact (h.positive (q, V) ⟨hq, hV⟩).ne'
  have hA : ContDiffAt ℝ k (logZ D q) (fun Y => (V Y : Amb (d+1))) :=
    (partZ_smooth h hV hq k).log hZ
  have hpen (y : g.X) : ContDiffAt ℝ k (fun w => D.b * penExtension D.tests D.penCut
      (chordU D q y w) + D.tests.wall (chordU D q y w)) (fun Y => (V Y : Amb (d+1))) := by
    have hkd : 0 < D.tests.kpen * D.tests.δ :=
      mul_pos h.valid.2.1 h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hu := chordU_smooth h q y hV k
    have h1 : ContDiffAt ℝ k (penExtension D.tests D.penCut)
        (chordU D q y fun Y => (V Y : Amb (d+1))) :=
      (penExtension_contDiff hkd D.penCut).contDiffAt.of_le (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ k D.tests.wall (chordU D q y fun Y => (V Y : Amb (d+1))) :=
      (wall_contDiffAt (wallFacts h.valid) (hin y)).of_le (by exact_mod_cast le_top)
    exact (contDiffAt_const.mul (h1.comp _ hu)).add (h2.comp _ hu)
  exact ((contDiffAt_const.mul (smoothEnergy_smooth q V k)).add hA).sub
    (ContDiffAt.sum fun y _ => hpen y)

/-- Every derivative of order at most nine of the integrand in the coarse field. -/
theorem kernel_jet (h : Regular D) {ac Ks Ch : ℝ} (hc : Controls D ac Ks Ch)
    (z : Sizes d D.tests D.penCut) {V : Config g.Y (d+1)} (hV : V ∈ chart (2 * D.tests.τ))
    (q : Config g.X (d+1)) {k : ℕ} (hk : k ≤ 9) (I : Fin k → g.Y) (v : Fin k → Amb (d+1))
    (hv : ∀ j, ‖v j‖ ≤ 1) {R : ℝ} (hR : ∑ x, ∑ j, decay g ac x (I j) ≤ R) :
    |iteratedFDeriv ℝ k (fun w => h.kernel (w, fun x => (q x : Amb (d+1))))
        (fun Y => (V Y : Amb (d+1))) (dirs I v)| ≤
      jetC z Ks Ch R * D.b ^ k * cutIntegrand D V q *
        (1 + ∑ x, (∑ j, decay g ac x (I j)) * wallFactor D V x q ^ 20) := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  have hw₀0 : ∀ Y, w₀ Y ≠ 0 := fun Y => spin_ne_zero (V Y)
  have hunit : (fun Y => unitSpin (w₀ Y) (hw₀0 Y)) = V := by
    funext Y
    exact Subtype.ext (hat_coe (V Y))
  set ρ : g.X → ℝ := fun x => ∑ j, decay g ac x (I j) with hρdef
  have hρ0 (x : g.X) : 0 ≤ ρ x := Finset.sum_nonneg fun _ _ => (decay_pos _ _ _).le
  have hR0 : 0 ≤ R := (Finset.sum_nonneg fun x _ => hρ0 x).trans hR
  have hwf (x : g.X) : 0 ≤ wallFactor D V x q :=
    add_nonneg zero_le_one (wallAt_nonneg h.valid _)
  set Φ : ℝ := 1 + ∑ x, ρ x * wallFactor D V x q ^ 20 with hΦ
  have hΦ1 : 1 ≤ Φ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun x _ => mul_nonneg (hρ0 x) (pow_nonneg (hwf x) _))
  have hrhs : 0 ≤ jetC z Ks Ch R * D.b ^ k * cutIntegrand D V q * Φ :=
    mul_nonneg (mul_nonneg (mul_nonneg (jetC_nonneg z hc.Ks_nonneg hc.Ch_nonneg hR0)
      (pow_nonneg (zero_le_one.trans hc.b_one) _)) (cutIntegrand_nonneg h hV q))
      (zero_le_one.trans hΦ1)
  by_cases hq : q ∈ chart D.tests.τ
  swap
  · have he : (fun w => h.kernel (w, fun x => (q x : Amb (d+1))))
        =ᶠ[𝓝 w₀] fun _ => 0 := by
      filter_upwards [eventually_ambient V hV] with w hw
      obtain ⟨hw0, -⟩ := hw
      rw [h.kernel_spin w hw0 q, indicator_of_notMem hq]
    rw [(he.iteratedFDeriv ℝ k).self_of_nhds]
    simpa using hrhs
  have hform := kernel_formula h hV hq
  rw [(hform.iteratedFDeriv ℝ k).self_of_nhds]
  by_cases hflat : ∃ x, 2 * D.tests.σ ≤ ‖diffA D q x w₀‖
  · obtain ⟨x, hx⟩ := hflat
    rw [formula_flat h hV hq hx]
    simpa using hrhs
  push Not at hflat
  have hchord (y : g.X) : residualChord q (D.centres V) y = ‖diffA D q y w₀‖ := by
    rw [residualChord, diffA, centreA w₀ hw₀0, hunit]
  have hU (y : g.X) : chordU D q y w₀ = residualChord q (D.centres V) y ^ 2 / 2 := by
    rw [chordU_eq w₀ hw₀0, hchord]
  have hin (y : g.X) : chordU D q y w₀ < 2 * D.tests.σ ^ 2 := by
    rw [chordU_eq w₀ hw₀0]
    have h1 := pow_lt_pow_left₀ (hflat y) (norm_nonneg _) two_ne_zero
    nlinarith only [h1]
  have hin0 (y : g.X) : 0 ≤ chordU D q y w₀ := by
    rw [hU]
    positivity
  have hmean (Y : g.Y) : ‖meanDir D q Y‖ = 1 := by
    have h1 := (h.residual V hV q fun x => by
      rw [hchord]
      exact (hflat x).le).2 Y
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (lt_trans (by norm_num) h1))
  have hW (y : g.X) : 1 + D.tests.wall (chordU D q y w₀) = wallFactor D V y q := by
    rw [wallFactor, wallAt, ← hU, ite_eq_left (hin y)]
  have hexp := formula_exp h hV hq hin
  rw [(hexp.iteratedFDeriv ℝ k).self_of_nhds]
  have hE : Real.exp (exponent D q w₀) = cutIntegrand D V q :=
    hexp.self_of_nhds.symm.trans (hform.self_of_nhds.symm.trans (h.kernel_coe V q))
  set lam : ℝ := Φ ^ (((20 : ℕ) : ℝ)⁻¹) with hlamdef
  have hlam : 1 ≤ lam := Real.one_le_rpow hΦ1 (by positivity)
  have hlam20 : lam ^ 20 = Φ :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans hΦ1) (by norm_num)
  have hblock1 := one_le_blockC z hc.Ks_nonneg hc.Ch_nonneg
  set B := blockC z Ks Ch * (R + 2) with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hblock1 (by linarith)
  have hpart (c : OrderedFinpartition k) (m : Fin c.length) :
      |iteratedFDeriv ℝ (c.partSize m) (exponent D q) w₀ (dirs I v ∘ c.emb m)| ≤
        B * D.b * lam ^ (c.partSize m + 1) := by
    have hs9 : c.partSize m ≤ 9 := (c.partSize_le m).trans hk
    have h1 := (exponent_jet h hc z (c.partSize_pos m) hs9 (I ∘ c.emb m) (v ∘ c.emb m)
      (fun _ => hv _) hV hq hin hin0 hmean).2
    refine h1.trans ?_
    rw [show (∑ y, decay g ac y ((I ∘ c.emb m) ⟨0, c.partSize_pos m⟩) *
        (1 + D.tests.wall (chordU D q y fun Y => (V Y : Amb (d+1)))) ^ (c.partSize m + 1)) =
        ∑ y, decay g ac y (I (c.emb m ⟨0, c.partSize_pos m⟩)) *
          wallFactor D V y q ^ (c.partSize m + 1) from
      Finset.sum_congr rfl fun y _ => by rw [← hW y]; rfl]
    have h2 := scaled_sum ρ (fun y => decay g ac y (I (c.emb m ⟨0, c.partSize_pos m⟩)))
      (fun y => wallFactor D V y q) hρ0
      (fun x => Finset.single_le_sum (f := fun j => decay g ac x (I j))
        (fun _ _ => (decay_pos _ _ _).le) (Finset.mem_univ _))
      hwf hR hlam hlam20 (p := c.partSize m + 1) (by omega)
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (zero_le_one.trans hblock1)
      (zero_le_one.trans hc.b_one))).trans_eq ?_
    rw [hB]
    ring
  have h1 := exp_jet_bound (H := exponent D q) (x := w₀) hk
    (exponent_smooth h hV hq hin k) (dirs I v) (M := B * D.b)
    (one_le_mul_of_one_le_of_one_le hB1 hc.b_one) hlam hlam20 hpart
  rw [hE] at h1
  refine h1.trans ?_
  have h0 : 0 ≤ D.b ^ k * cutIntegrand D V q * Φ :=
    mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hc.b_one) _)
      (cutIntegrand_nonneg h hV q)) (zero_le_one.trans hΦ1)
  have h2 : (B * D.b) ^ k ≤ B ^ 9 * D.b ^ k := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 hk)
      (pow_nonneg (zero_le_one.trans hc.b_one) _)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 partCount_nonneg)
    (mul_nonneg (cutIntegrand_nonneg h hV q) (zero_le_one.trans hΦ1))
  unfold jetC
  rw [← hB]
  nlinarith only [h3]

end

end SigmaModel.RegularNinthDerivative
