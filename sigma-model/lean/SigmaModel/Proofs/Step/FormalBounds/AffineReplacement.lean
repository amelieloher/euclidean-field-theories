module

public import SigmaModel.Proofs.Step.FormalBounds.ReplacementLine

/-!
# A uniformly bounded affine replacement path (L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem kernel_scale_abs {X Y : Type} {A : X → Y → ℝ} {d : X → Y → ℝ}
    {c B : ℝ} (hA : KernelLe d c A B B) (r : ℝ) :
    KernelLe d c (fun x y => r * A x y) (|r| * B) (|r| * B) := by
  have h := kernel_scale (abs_nonneg r) hA
  constructor
  · intro x
    simpa only [Real.norm_eq_abs, abs_mul, abs_abs] using h.1 x
  · intro y
    simpa only [Real.norm_eq_abs, abs_mul, abs_abs] using h.2 y

private theorem kernel_affine {X Y : Type} {A D : X → Y → ℝ} {d : X → Y → ℝ}
    {c B t : ℝ} (hA : KernelLe d c A B B) (hD : KernelLe d c D t t)
    {s : ℝ} (hs : 0 < s) (ht : t ≤ s) (u : ℝ) :
    KernelLe d c (fun x y => A x y - (u / s) * D x y) (B + |u|) (B + |u|) := by
  have h := kernel_add hA (kernel_scale_abs hD (-(u / s)))
  have hle : |-(u / s)| * t ≤ |u| := by
    rw [abs_neg, abs_div, abs_of_pos hs]
    calc
      _ ≤ |u| / s * s :=
        mul_le_mul_of_nonneg_left ht (div_nonneg (abs_nonneg _) hs.le)
      _ = _ := div_mul_cancel₀ _ hs.ne'
  simpa only [neg_mul, ← sub_eq_add_neg] using
    kernel_mono h (add_le_add_right hle B) (add_le_add_right hle B)

private theorem family_affine {h : ℕ} {A D : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    {σ B t s : ℝ} (hA : FamilyLe σ B A) (hD : FamilyLe σ t D)
    (hs : 0 < s) (ht : t ≤ s) (u : ℝ) :
    FamilyLe σ (B + |u|) (fun r => A r - (u / s) * D r) := by
  intro S
  have hweight (r : Fin h → Site 0 0 × Site 0 0) : 0 ≤ pairWeight σ r := by
    unfold pairWeight polyWeight
    apply add_nonneg
    · exact Finset.prod_nonneg fun _ _ => by positivity
    · split_ifs <;> positivity
  calc
    _ ≤ ∑ r ∈ S, (|A r| + |u / s| * |D r|) * pairWeight σ r := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_right _ (hweight r)
      rw [← abs_mul]
      exact abs_sub _ _
    _ = (∑ r ∈ S, |A r| * pairWeight σ r) +
        |u / s| * (∑ r ∈ S, |D r| * pairWeight σ r) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ ≤ B + |u / s| * t :=
      add_le_add (hA S) (mul_le_mul_of_nonneg_left (hD S) (abs_nonneg _))
    _ ≤ B + |u| := by
      rw [abs_div, abs_of_pos hs]
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left ht (div_nonneg (abs_nonneg _) hs.le)).trans
        (div_mul_cancel₀ _ hs.ne').le

@[expose] noncomputable def affineOps (O U : StepOps G G') (s u : ℝ) : StepOps G G' where
  cov x y := O.cov x y - (u / s) * (O.cov x y - U.cov x y)
  pred x y := O.pred x y - (u / s) * (O.pred x y - U.pred x y)
  avg x y := O.avg x y - (u / s) * (O.avg x y - U.avg x y)
  root x y := O.root x y - (u / s) * (O.root x y - U.root x y)
  root' x y := O.root' x y - (u / s) * (O.root' x y - U.root' x y)
  isoM x y := O.isoM x y - (u / s) * (O.isoM x y - U.isoM x y)
  isoN x y := O.isoN x y - (u / s) * (O.isoN x y - U.isoN x y)

@[expose] noncomputable def affinePoly (A D : PolyCoef) (s u : ℝ) : PolyCoef :=
  fun j h r => A j h r - (u / s) * (A j h r - D j h r)

theorem affine_curve (a b s : ℝ) :
    ParameterCurve 1 (fun u => a - (u / s) * (a - b)) := by
  have h := curve_mul curve_id (curve_const ((a - b) / s) 0)
  have h' := curve_sub (curve_const a 1) h
  convert h' using 1
  funext u
  dsimp [id]
  ring

theorem affineOps_small {I : FormalInput G G'} {U : StepOps G G'}
    {c B t s : ℝ} (hI : I.ops.SmallOn I.grid I.fine I.coarse c B)
    (hD : (I.ops.sub U).SmallOn I.grid I.fine I.coarse c t) (hs : 0 < s) (ht : t ≤ s)
    (u : ℝ) :
    (affineOps I.ops U s u).SmallOn I.grid I.fine I.coarse c (B + |u|) :=
  ⟨kernel_affine hI.cov hD.cov hs ht u, kernel_affine hI.pred hD.pred hs ht u,
    kernel_affine hI.avg hD.avg hs ht u, kernel_affine hI.root hD.root hs ht u,
    kernel_affine hI.root' hD.root' hs ht u, kernel_affine hI.isoM hD.isoM hs ht u,
    kernel_affine hI.isoN hD.isoN hs ht u⟩

theorem affinePoly_box {A D : PolyCoef} {σ : ℕ × ℕ → ℝ}
    {B t s : ℝ} (hA : InBox σ (fun _ => B) A) (hD : InBox σ (fun _ => t) (A - D))
    (hs : 0 < s) (ht : t ≤ s) (u : ℝ) :
    InBox σ (fun _ => B + |u|) (affinePoly A D s u) :=
  fun k hk => family_affine (hA k hk) (hD k hk) hs ht u

/-- The normalized replacement curve with endpoint s and bound B + |u|. -/
@[expose] noncomputable def ReplacementLine.affine {p : BoundParams} (d : BoundData p)
    (hc : 0 < p.c) (hσ : ∀ k, 0 < p.σ k) (hB : 0 ≤ p.B)
    (U : StepOps d.X d.X') (A : PolyCoef) {t s : ℝ} (hs : 0 < s) (ht : t ≤ s)
    (hU : (d.I.ops.sub U).SmallOn d.I.grid d.I.fine d.I.coarse p.c t)
    (hA : InBox p.σ (fun _ => t) (d.I.poly - A)) : ReplacementLine d.I p.c p.σ where
  B u := p.B + |u|
  ops := affineOps d.I.ops U s
  poly := affinePoly d.I.poly A s
  rate_pos := hc
  poly_pos := hσ
  bound_nonneg u := add_nonneg hB (abs_nonneg u)
  lawful := d.lawful
  coarse := d.coarse
  sym_nonempty := d.nonempty
  bounded_ops := affineOps_small d.small hU hs ht
  bounded_poly := affinePoly_box d.box hA hs ht
  cov_curve x y := affine_curve (d.I.ops.cov x y) (U.cov x y) s
  avg_curve x y := affine_curve (d.I.ops.avg x y) (U.avg x y) s
  root_curve x y := affine_curve (d.I.ops.root x y) (U.root x y) s
  root'_curve x y := affine_curve (d.I.ops.root' x y) (U.root' x y) s
  isoM_curve x y := affine_curve (d.I.ops.isoM x y) (U.isoM x y) s
  isoN_curve x y := affine_curve (d.I.ops.isoN x y) (U.isoN x y) s
  poly_curve j h r := affine_curve (d.I.poly j h r) (A j h r) s

omit [AddCommGroup G] [AddCommGroup G'] in
theorem affine_cov (O U : StepOps G G') (s u : ℝ) (x y : G) :
    (affineOps O U s u).cov x y = O.cov x y + u * ((U.cov x y - O.cov x y) / s) := by
  unfold affineOps
  ring

omit [AddCommGroup G] [AddCommGroup G'] in
theorem affineOps_zero (O U : StepOps G G') (s : ℝ) : affineOps O U s 0 = O := by
  cases O
  simp [affineOps]

omit [AddCommGroup G] [AddCommGroup G'] in
theorem affineOps_end (O U : StepOps G G') {s : ℝ} (hs : s ≠ 0) :
    affineOps O U s s = U := by
  cases U
  simp [affineOps, div_self hs]

theorem affinePoly_zero (A D : PolyCoef) (s : ℝ) : affinePoly A D s 0 = A := by
  funext j h r
  simp [affinePoly]

theorem affinePoly_end (A D : PolyCoef) {s : ℝ} (hs : s ≠ 0) :
    affinePoly A D s s = D := by
  funext j h r
  simp [affinePoly, div_self hs]

end SigmaModel.FormalBoundsEstimates
