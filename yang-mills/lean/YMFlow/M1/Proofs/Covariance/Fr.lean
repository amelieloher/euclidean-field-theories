module

public import YMFlow.M1.Proofs.Covariance.Decay
public import YMFlow.M1.Proofs.Covariance.Pair
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: finite range translation invariant kernels acting on finitely supported fields
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

/-- The kernel with the coefficient `c i i' z` from `(x, i)` to `(x + z, i')`. -/
def FR (c : Dir → Dir → Pt ℤ →₀ ℝ) : Kern := fun e f => c e.2 f.2 (f.1 - e.1)

theorem FR_transInv (c : Dir → Dir → Pt ℤ →₀ ℝ) : (FR c).TransInv := by
  intro v e e'
  simp [FR]

/-- The links `f` with `FR c e f ≠ 0`. -/
def outSet (c : Dir → Dir → Pt ℤ →₀ ℝ) (e : Link ℤ) : Finset (Link ℤ) :=
  Finset.univ.biUnion fun i' : Dir => (c e.2 i').support.image fun z => (e.1 + z, i')

/-- The links `e` with `FR c e f ≠ 0`. -/
def inSet (c : Dir → Dir → Pt ℤ →₀ ℝ) (f : Link ℤ) : Finset (Link ℤ) :=
  Finset.univ.biUnion fun i : Dir => (c i f.2).support.image fun z => (f.1 - z, i)

theorem mem_outSet {c : Dir → Dir → Pt ℤ →₀ ℝ} {e f : Link ℤ} (h : FR c e f ≠ 0) :
    f ∈ outSet c e := by
  simp only [outSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finsupp.mem_support_iff]
  exact ⟨f.2, f.1 - e.1, h, Prod.ext (by simp) rfl⟩

theorem mem_inSet {c : Dir → Dir → Pt ℤ →₀ ℝ} {e f : Link ℤ} (h : FR c e f ≠ 0) :
    e ∈ inSet c f := by
  simp only [inSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finsupp.mem_support_iff]
  exact ⟨e.2, f.1 - e.1, h, Prod.ext (by simp) rfl⟩

theorem FR_eq_zero_out {c : Dir → Dir → Pt ℤ →₀ ℝ} {e f : Link ℤ} (h : f ∉ outSet c e) :
    FR c e f = 0 := by
  by_contra hne
  exact h (mem_outSet hne)

/-- The sum of the absolute values of all the coefficients. -/
def coefSum (c : Dir → Dir → Pt ℤ →₀ ℝ) : ℝ :=
  ∑ i : Dir, ∑ i' : Dir, ∑ z ∈ (c i i').support, |c i i' z|

theorem sum_out_le (c : Dir → Dir → Pt ℤ →₀ ℝ) (e : Link ℤ) :
    ∑ f ∈ outSet c e, |FR c e f| ≤ coefSum c := by
  have h1 : ∑ f ∈ outSet c e, |FR c e f| = ∑ i' : Dir, ∑ z ∈ (c e.2 i').support, |c e.2 i' z| := by
    unfold outSet
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun z _ => ?_
        simp [FR]
      · intro z _ z' _ h
        have := congrArg Prod.fst h
        simpa using this
    · intro i' _ j' _ hij
      refine Finset.disjoint_left.2 fun f hf hf' => hij ?_
      simp only [Finset.mem_image] at hf hf'
      obtain ⟨z, _, rfl⟩ := hf
      obtain ⟨z', _, h⟩ := hf'
      exact (congrArg Prod.snd h).symm
  rw [h1]
  unfold coefSum
  exact Finset.single_le_sum (f := fun i : Dir => ∑ i' : Dir, ∑ z ∈ (c i i').support, |c i i' z|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ e.2)

theorem FR_rowB (c : Dir → Dir → Pt ℤ →₀ ℝ) : Lib.Torus.RowB (FR c) (coefSum c) := by
  intro e
  have hs : Summable fun f => |FR c e f| :=
    summable_of_ne_finset_zero (s := outSet c e) fun f hf => by
      rw [FR_eq_zero_out hf, abs_zero]
  refine ⟨hs, ?_⟩
  rw [tsum_eq_sum (s := outSet c e) fun f hf => by rw [FR_eq_zero_out hf, abs_zero]]
  exact sum_out_le c e

theorem FR_tsum {c : Dir → Dir → Pt ℤ →₀ ℝ} (e : Link ℤ) (g : Link ℤ → ℝ) :
    (FR c).act g e = ∑ f ∈ outSet c e, FR c e f * g f := by
  rw [Lib.SUChart.act_def]
  exact tsum_eq_sum fun f hf => by rw [FR_eq_zero_out hf, zero_mul]

/-- The action of `FR c` on a finitely supported field. -/
def actF (c : Dir → Dir → Pt ℤ →₀ ℝ) (g : Link ℤ →₀ ℝ) : Link ℤ →₀ ℝ :=
  Finsupp.onFinset (g.support.biUnion fun f => inSet c f) (fun e => (FR c).act ⇑g e) (by
    intro e he
    simp only [Finset.mem_biUnion]
    by_contra hcon
    apply he
    rw [Lib.SUChart.act_def]
    have : ∀ f : Link ℤ, FR c e f * g f = 0 := by
      intro f
      by_cases hf : g f = 0
      · rw [hf, mul_zero]
      · by_contra hne
        have h1 : FR c e f ≠ 0 := fun h => hne (by rw [h, zero_mul])
        exact hcon ⟨f, Finsupp.mem_support_iff.2 hf, mem_inSet h1⟩
    exact (tsum_congr this).trans tsum_zero)

theorem actF_apply (c : Dir → Dir → Pt ℤ →₀ ℝ) (g : Link ℤ →₀ ℝ) (e : Link ℤ) :
    actF c g e = (FR c).act ⇑g e := by
  simp [actF, Finsupp.onFinset_apply]

theorem actF_add (c : Dir → Dir → Pt ℤ →₀ ℝ) (g g' : Link ℤ →₀ ℝ) :
    actF c (g + g') = actF c g + actF c g' := by
  ext e
  simp only [actF_apply, Finsupp.add_apply, FR_tsum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by simp [mul_add]

theorem actF_smul (c : Dir → Dir → Pt ℤ →₀ ℝ) (a : ℝ) (g : Link ℤ →₀ ℝ) :
    actF c (a • g) = a • actF c g := by
  ext e
  simp only [actF_apply, Finsupp.smul_apply, FR_tsum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by simp [mul_left_comm]

theorem actF_zero (c : Dir → Dir → Pt ℤ →₀ ℝ) : actF c 0 = 0 := by
  ext e
  simp [actF_apply, FR_tsum]

theorem actF_sub (c : Dir → Dir → Pt ℤ →₀ ℝ) (g g' : Link ℤ →₀ ℝ) :
    actF c (g - g') = actF c g - actF c g' := by
  have h := actF_add c g ((-1 : ℝ) • g')
  have h2 := actF_smul c (-1 : ℝ) g'
  rw [h2] at h
  simpa [sub_eq_add_neg] using h

/-! ## The Fourier transform of `actF` -/

theorem summable_four {A : Field ℤ ℝ} (hA : Summable fun e => |A e|) (k : Dir → ℝ) (i : Dir) :
    Summable fun x : Pt ℤ => (A (x, i) : ℂ) * star (ewave k x) := by
  have hinj : Function.Injective fun x : Pt ℤ => ((x, i) : Link ℤ) := fun a b h => (Prod.mk.inj h).1
  refine Summable.of_norm ((hA.comp_injective hinj).congr fun x => ?_)
  simp [Lib.Misc.norm_wave]

theorem fourierField_add {A B : Field ℤ ℝ} (hA : Summable fun e => |A e|)
    (hB : Summable fun e => |B e|) (k : Dir → ℝ) :
    fourierField (A + B) k = fourierField A k + fourierField B k := by
  funext i
  simp only [fourierField, Pi.add_apply]
  rw [← (summable_four hA k i).tsum_add (summable_four hB k i)]
  exact tsum_congr fun x => by push_cast; ring

theorem fourierField_smul (a : ℝ) (A : Field ℤ ℝ) (k : Dir → ℝ) :
    fourierField (a • A) k = (a : ℂ) • fourierField A k := by
  funext i
  simp only [fourierField, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun x => by push_cast; ring

theorem summable_finsupp (g : Link ℤ →₀ ℝ) : Summable fun e => |g e| :=
  summable_of_ne_finset_zero (s := g.support) fun e he => by
    rw [Finsupp.notMem_support_iff.1 he, abs_zero]

end YMFlow.M1.Covariance
