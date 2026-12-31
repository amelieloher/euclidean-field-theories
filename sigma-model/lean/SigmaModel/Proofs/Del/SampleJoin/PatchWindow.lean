module

public import SigmaModel.Proofs.Del.SampleJoin.SampledArc
public import SigmaModel.Proofs.Del.SampleJoin.SamplingWindow
public import SigmaModel.Proofs.Del.SampleJoin.Margins

/-!
# The common lattice patch of DelSampleJoin

Inside the D4 readout window each patched configuration reads its own
continuum field. Off the patch all pieces have the common exterior. Small
chords and the original cutoff energy then supply margins, P2:L4505–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del Set

noncomputable section

variable {R : ℕ} [NeZero R]

@[expose] def sampleSupport (o : Site R R) (r h : ℝ) := ball o (Nat.ceil (r / h))

@[expose] def readoutWindow (o : Site R R) (r h : ℝ) :=
  ball o (Nat.ceil (100 * (r + 10) / h))

@[expose] def pathBall (o : Site R R) (r h : ℝ) := ball o (Nat.ceil (pathRadius r / h))

structure PatchWindow (t : Tests) (o : Site R R) (r h δ : ℝ) where
  base : Spins R 3
  seed : Spins R 3
  hg : 0 < h
  hsmall : h ≤ 1
  radius : 1 ≤ r
  side : 1000 * (pathRadius r + 10) / h < R
  c : ℝ
  c_nonneg : 0 ≤ c
  base_energy : Ecut t.rate base ≤ c ^ Compact.p
  base_threshold : c + 2 * δ ≤ t.τ
  seed_threshold : ℝ
  seed_chords : chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) seed_threshold seed
  seed_margin : seed_threshold + 2 * δ ≤ min t.τ t.ε
  cutoff_window :
    Nat.ceil (pathRadius r / h) + 2 * t.rcut + 2 ≤ Nat.ceil (100 * (pathRadius r + 10) / h)
  seed_off : agreesOff (pathBall o r h) base seed
  anchor : JoinContField
  anchor_reads : ∀ x ∈ readoutWindow o r h, (seed x : Amb 3) = anchor (nodePoint h o x)

variable {t : Tests} {o : Site R R} {r h δ : ℝ}

theorem PatchWindow.side_for_increment (p : PatchWindow t o r h δ) :
    100000 * (r + 5) / h < R := by
  refine lt_of_le_of_lt ?_ p.side
  apply div_le_div_of_nonneg_right _ p.hg.le
  unfold pathRadius blendRadius
  linarith [p.radius]

theorem PatchWindow.support_subset (p : PatchWindow t o r h δ) :
    sampleSupport o r h ⊆ pathBall o r h := by
  apply ball_subset_of_le
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ p.hg.le
  have hr := p.radius
  unfold pathRadius blendRadius
  linarith

theorem PatchWindow.support_subset_window (p : PatchWindow t o r h δ) :
    sampleSupport o r h ⊆ readoutWindow o r h := by
  apply ball_subset_of_le
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right (by linarith [p.radius]) p.hg.le

theorem PatchWindow.node_mem (p : PatchWindow t o r h δ) {x : Site R R}
    (hx : x ∈ readoutWindow o r h) : nodePoint h o x ∈ joinContRegion (bufferRadius r) :=
  readout_node_in_buffer p.hg p.hsmall p.radius hx

def PatchWindow.sample (p : PatchWindow t o r h δ) (v : JoinContField) : Spins R 3 :=
  if hu : ∀ x ∈ sampleSupport o r h, ‖v (nodePoint h o x)‖ = 1 then
    patchSample (sampleSupport o r h) p.seed (fun x => v (nodePoint h o x)) hu
  else p.seed

theorem PatchWindow.sample_eq_patch (p : PatchWindow t o r h δ)
    {v : JoinContField} (hv : JoinContRegular (bufferRadius r) v) :
    p.sample v = patchSample (sampleSupport o r h) p.seed (fun x => v (nodePoint h o x))
      (fun _ hx => hv.2 _ (p.node_mem (p.support_subset_window hx))) := by
  rw [sample, dite_eq_left (fun _ hx => hv.2 _ (p.node_mem (p.support_subset_window hx)))]

theorem PatchWindow.sample_off (p : PatchWindow t o r h δ)
    (v : JoinContField) : agreesOff (sampleSupport o r h) p.seed (p.sample v) := by
  intro x hx
  unfold sample
  split
  · exact (patchSample_apply_off hx).symm
  · rfl

theorem PatchWindow.sample_reads (p : PatchWindow t o r h δ)
    {v : JoinContField} (hv : JoinContRegular (bufferRadius r) v)
    (he : EqOn v p.anchor (Metric.ball (0 : E2) r)ᶜ) :
    ∀ x ∈ readoutWindow o r h, (p.sample v x : Amb 3) = v (nodePoint h o x) := by
  intro x hx
  by_cases hA : x ∈ sampleSupport o r h
  · rw [p.sample_eq_patch hv, patchSample_apply hA]
  · rw [← p.sample_off v x hA, p.anchor_reads x hx, he (support_node_off p.hg hA)]

theorem PatchWindow.sample_agreesOff (p : PatchWindow t o r h δ) (v : JoinContField) :
    agreesOff (pathBall o r h) p.base (p.sample v) :=
  fun x hx => (p.seed_off x hx).trans (p.sample_off v x (fun hy => hx (p.support_subset hy)))

theorem PatchWindow.sample_anchor (p : PatchWindow t o r h δ)
    (hv : JoinContRegular (bufferRadius r) p.anchor) : p.sample p.anchor = p.seed := by
  funext x
  by_cases hx : x ∈ sampleSupport o r h
  · apply Subtype.ext
    rw [p.sample_reads hv (fun _ _ => rfl) x (p.support_subset_window hx),
      p.anchor_reads x (p.support_subset_window hx)]
  · exact (p.sample_off p.anchor x hx).symm

theorem PatchWindow.sample_chords (p : PatchWindow t o r h δ)
    {v : JoinContField} (hv : JoinContRegular (bufferRadius r) v)
    (he : EqOn v p.anchor (Metric.ball (0 : E2) r)ᶜ)
    {B : ℝ} (hB : ∀ x ∈ joinContRegion (2 * r + 5), ‖fderiv ℝ v x‖ ≤ B) :
    chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) (max p.seed_threshold (B * h))
      (p.sample v) := by
  let n := Nat.ceil (100 * (pathRadius r + 10) / h)
  let n₀ := Nat.ceil (r / h)
  let n₁ := n₀ + 1
  have hr := p.radius
  have hrad : 0 ≤ pathRadius r := by unfold pathRadius blendRadius; linarith
  have hside : 2 * (n + 1) < R := by
    have hc := (Nat.ceil_lt_add_one
      (div_nonneg (by positivity : 0 ≤ 100 * (pathRadius r + 10)) p.hg.le)).le
    have hn := mul_le_mul_of_nonneg_right hc p.hg.le
    rw [add_mul, div_mul_cancel₀ _ p.hg.ne', one_mul] at hn
    have hR := (div_lt_iff₀ p.hg).mp p.side
    have hn' : (2 : ℝ) * ((n : ℝ) + 1) < R := by
      apply (mul_lt_mul_iff_left₀ p.hg).mp
      nlinarith only [hn, hR, hrad, p.hsmall]
    exact_mod_cast hn'
  have hceil := (Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ r) p.hg.le)).le
  have hn := mul_le_mul_of_nonneg_right hceil p.hg.le
  rw [add_mul, div_mul_cancel₀ _ p.hg.ne', one_mul] at hn
  have hread : n₁ ≤ Nat.ceil (100 * (r + 10) / h) := by
    have hle : (n₁ : ℝ) ≤ 100 * (r + 10) / h := by
      apply (le_div_iff₀ p.hg).mpr
      simp only [n₁, Nat.cast_add, Nat.cast_one]
      nlinarith only [hn, hr, p.hsmall]
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hn₁ : 2 * h * n₁ < 2 * r + 5 + 2 := by
    simp only [n₁, Nat.cast_add, Nat.cast_one]
    nlinarith only [hn, p.hsmall]
  have hsub : joinContRegion (2 * r + 5) ⊆ joinContRegion (bufferRadius r) := by
    apply Metric.ball_subset_ball
    unfold bufferRadius
    linarith
  have hv' : JoinContRegular (2 * r + 5) v := ⟨hv.1.mono hsub, fun x hx => hv.2 x (hsub hx)⟩
  rw [p.sample_eq_patch hv]
  refine patchSample_chordWindow p.hg (fun _ hx => hx) le_rfl hside hn₁
    p.seed_chords hv' hB ?_
  intro x hx
  have h := p.sample_reads hv he x (ball_subset_of_le hread hx)
  rw [p.sample_eq_patch hv] at h
  exact h

theorem PatchWindow.sample_margin (p : PatchWindow t o r h δ)
    {v : JoinContField} (hv : JoinContRegular (bufferRadius r) v)
    (he : EqOn v p.anchor (Metric.ball (0 : E2) r)ᶜ)
    {B : ℝ} (hB : ∀ x ∈ joinContRegion (2 * r + 5), ‖fderiv ℝ v x‖ ≤ B)
    (hguard : B * h + 2 * δ ≤ min t.τ t.ε) :
    marginAt t (pathBall o r h) δ (p.sample v) := by
  have hch := p.sample_chords hv he hB
  apply marginAt_of_chordWindow p.c_nonneg p.base_energy p.base_threshold
    _ (p.sample_agreesOff v)
    (fun e he => hch e (ball_subset_of_le p.cutoff_window he))
  rw [← max_add_add_right]
  exact max_le p.seed_margin hguard

end
end SigmaModel.DelSampleJoin
