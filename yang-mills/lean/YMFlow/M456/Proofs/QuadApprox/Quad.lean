module

public import YMFlow.Paper.Defs.S13
public import YMFlow.M1.Defs.Nodes
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# l.quadapprox, helper: quadratic functions of the Gaussian field

`V(q) = ½ Σ q C̃ q C̃` (the right side of the covariance clause of x.gaussianenergy with `q' = q`);
`|V(q)| ≤ ½ S² (Σ|q|)²` when `|C̃| ≤ S`; `centredQuad` is additive where the double sums converge
absolutely; if `a - b = c + d` entrywise then `E[(a° - b°)²] ≤ 2V(c) + 2V(d)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

variable {N : ℕ}

/-- `V(q) = ½ Σ q(x,y) C̃(y,z) q(z,w) C̃(w,x)`. -/
def Vq (Γ : Kern) (q : LMat N) : ℝ :=
  (1 / 2) * ∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
    q xyzw.1.1 xyzw.1.2 * scalarCov Γ xyzw.1.2 xyzw.2.1 * q xyzw.2.1 xyzw.2.2 * scalarCov Γ xyzw.2.2 xyzw.1.1

/-- The sum of the absolute entries. -/
def absSum (q : LMat N) : ℝ := ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), |q xy.1 xy.2|

theorem abs_Vq_le {Γ : Kern} {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ x y : Link ℤ × LieIdx N, |scalarCov Γ x y| ≤ S)
    {q : LMat N} (hq : q.AbsSummable) : |Vq Γ q| ≤ (1 / 2) * S ^ 2 * absSum q ^ 2 := by
  have hp : Summable fun xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) => |q xyzw.1.1 xyzw.1.2| * |q xyzw.2.1 xyzw.2.2| :=
    Summable.mul_of_nonneg hq hq (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  have hb : ∀ xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
      ‖q xyzw.1.1 xyzw.1.2 * scalarCov Γ xyzw.1.2 xyzw.2.1 * q xyzw.2.1 xyzw.2.2 *
        scalarCov Γ xyzw.2.2 xyzw.1.1‖ ≤ S ^ 2 * (|q xyzw.1.1 xyzw.1.2| * |q xyzw.2.1 xyzw.2.2|) := by
    intro xyzw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 := hS xyzw.1.2 xyzw.2.1
    have h2 := hS xyzw.2.2 xyzw.1.1
    have h3 := abs_nonneg (q xyzw.1.1 xyzw.1.2)
    have h4 := abs_nonneg (q xyzw.2.1 xyzw.2.2)
    have h5 := abs_nonneg (scalarCov Γ xyzw.1.2 xyzw.2.1)
    calc |q xyzw.1.1 xyzw.1.2| * |scalarCov Γ xyzw.1.2 xyzw.2.1| * |q xyzw.2.1 xyzw.2.2| *
          |scalarCov Γ xyzw.2.2 xyzw.1.1|
        ≤ |q xyzw.1.1 xyzw.1.2| * S * |q xyzw.2.1 xyzw.2.2| * S := by gcongr
      _ = S ^ 2 * (|q xyzw.1.1 xyzw.1.2| * |q xyzw.2.1 xyzw.2.2|) := by ring
  have hs := Summable.of_norm_bounded (hp.mul_left (S ^ 2)) hb
  unfold Vq
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
        q xyzw.1.1 xyzw.1.2 * scalarCov Γ xyzw.1.2 xyzw.2.1 * q xyzw.2.1 xyzw.2.2 *
          scalarCov Γ xyzw.2.2 xyzw.1.1|
      ≤ ∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
          S ^ 2 * (|q xyzw.1.1 xyzw.1.2| * |q xyzw.2.1 xyzw.2.2|) := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hb (hp.mul_left _))
    _ = S ^ 2 * absSum q ^ 2 := by
        rw [tsum_mul_left, absSum, pow_two (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), |q xy.1 xy.2|),
          Summable.tsum_mul_tsum hq hq hp]

/-- The coordinate double sum of `q` at `a` converges absolutely. -/
def CoordSum (q : LMat N) (a : Field ℤ (Lie N)) : Prop :=
  Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => |coordOf a xy.1 * q xy.1 xy.2 * coordOf a xy.2|

theorem coordSum_add {q q' : LMat N} {a : Field ℤ (Lie N)} (h : CoordSum q a) (h' : CoordSum q' a) :
    CoordSum (q + q') a := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun xy => ?_) (h.add h')
  simp only [Pi.add_apply, mul_add, add_mul]
  exact abs_add_le _ _

theorem summable_trace {Γ : Kern} {S : ℝ} (hS : ∀ x y : Link ℤ × LieIdx N, |scalarCov Γ x y| ≤ S)
    {q : LMat N} (hq : q.AbsSummable) :
    Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) => q xy.1 xy.2 * scalarCov Γ xy.2 xy.1 := by
  refine Summable.of_norm_bounded (hq.mul_right S) fun xy => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hS _ _) (abs_nonneg _)

theorem centredQuad_add {Γ : Kern} {S : ℝ} (hS : ∀ x y : Link ℤ × LieIdx N, |scalarCov Γ x y| ≤ S)
    {q q' : LMat N} (hq : q.AbsSummable) (hq' : q'.AbsSummable) {a : Field ℤ (Lie N)}
    (ha : CoordSum q a) (ha' : CoordSum q' a) :
    centredQuad (q + q') Γ a = centredQuad q Γ a + centredQuad q' Γ a := by
  unfold centredQuad
  simp only [Pi.add_apply, mul_add, add_mul]
  rw [(summable_abs_iff.1 ha).tsum_add (summable_abs_iff.1 ha'),
    (summable_trace hS hq).tsum_add (summable_trace hS hq')]
  ring

theorem absSummable_add {q q' : LMat N} (hq : q.AbsSummable) (hq' : q'.AbsSummable) :
    (q + q').AbsSummable :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun xy => by simp only [Pi.add_apply]; exact abs_add_le _ _)
    (hq.add hq')

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

/-- If `a - b = c + d` entrywise, then `E[(a° - b°)²] ≤ 2V(c) + 2V(d)`. -/
theorem quad_diff_bound {S : ℝ} (hS : ∀ x y : Link ℤ × LieIdx N, |scalarCov Γ x y| ≤ S)
    (H1 : ∀ q : LMat N, q.AbsSummable → (∀ᵐ υ ∂P, CoordSum q (A υ)) ∧
      MemLp (fun υ => centredQuad q Γ (A υ)) 2 P)
    (H2 : ∀ q : LMat N, q.AbsSummable → q.IsSymm → q.VanishesOnGrad →
      ∫ υ, centredQuad q Γ (A υ) * centredQuad q Γ (A υ) ∂P = Vq Γ q)
    {a b c d : LMat N} (habcd : ∀ x y, a x y = b x y + (c x y + d x y))
    (ha : a.AbsSummable) (hb : b.AbsSummable) (hc : c.AbsSummable) (hd : d.AbsSummable)
    (hcs : c.IsSymm) (hcv : c.VanishesOnGrad) (hds : d.IsSymm) (hdv : d.VanishesOnGrad) :
    MemLp (fun υ => centredQuad a Γ (A υ) - centredQuad b Γ (A υ)) 2 P ∧
      ∫ υ, (centredQuad a Γ (A υ) - centredQuad b Γ (A υ)) ^ 2 ∂P ≤ 2 * Vq Γ c + 2 * Vq Γ d := by
  refine ⟨(H1 a ha).2.sub (H1 b hb).2, ?_⟩
  have hae : (fun υ => (centredQuad a Γ (A υ) - centredQuad b Γ (A υ)) ^ 2) =ᵐ[P]
      fun υ => (centredQuad c Γ (A υ) + centredQuad d Γ (A υ)) ^ 2 := by
    filter_upwards [(H1 b hb).1, (H1 c hc).1, (H1 d hd).1] with υ h1 h2 h3
    have he : a = b + (c + d) := funext fun x => funext fun y => habcd x y
    rw [he, centredQuad_add hS hb (absSummable_add hc hd) h1 (coordSum_add h2 h3),
      centredQuad_add hS hc hd h2 h3]
    ring
  rw [integral_congr_ae hae]
  have hX := (H1 c hc).2.integrable_sq
  have hY := (H1 d hd).2.integrable_sq
  have hXY : Integrable (fun υ => (centredQuad c Γ (A υ) + centredQuad d Γ (A υ)) ^ 2) P :=
    ((H1 c hc).2.add (H1 d hd).2).integrable_sq
  calc ∫ υ, (centredQuad c Γ (A υ) + centredQuad d Γ (A υ)) ^ 2 ∂P
      ≤ ∫ υ, (2 * centredQuad c Γ (A υ) ^ 2 + 2 * centredQuad d Γ (A υ) ^ 2) ∂P := by
        refine integral_mono hXY ((hX.const_mul 2).add (hY.const_mul 2)) fun υ => ?_
        nlinarith [sq_nonneg (centredQuad c Γ (A υ) - centredQuad d Γ (A υ))]
    _ = 2 * Vq Γ c + 2 * Vq Γ d := by
        rw [integral_add (hX.const_mul 2) (hY.const_mul 2), integral_const_mul, integral_const_mul,
          ← H2 c hc hcs hcv, ← H2 d hd hds hdv]
        simp only [sq]

end YMFlow.M456.Proofs.QuadApprox
