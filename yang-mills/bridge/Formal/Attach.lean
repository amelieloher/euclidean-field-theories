import Power

/-!
For the local variance and resolvent measurements one can require extra
coarser levels. The hypotheses here only compare those readings on a
trajectory with this buffer. We extend the reading to other segments by
using the auxiliary normalization at entries where the estimate is unknown.
The resulting auxiliary function will agree with the measurement throughout
the interval retained in the conclusion.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS.PrefixFamily

open Filter Lattice RG RG.Supply RG.Shoot Fixed
open scoped Topology

variable {G : Gauge} {p : Sheet G} {L : Side} (F : PrefixFamily p L)

/-- On every high segment running to m, the measurement R agrees with the
auxiliary Z to second order in inverse stiffness at all sufficiently high
levels. The lower index t for this comparison may depend on m. -/
def Attached (Z R : F.Readings) (A : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ t : ℕ, m ≤ t ∧ ∀ N v, t ≤ N → ∀ T : Trail (F.levels N) v,
    Competes (F.R N) v N m T → ∀ i, t ≤ i → i ≤ N →
      |R N v i (T i) - Z N v i (T i)| ≤ A/F.grid i^2

variable {F} {Z R : F.Readings} {q W A : ℝ} {s : ℕ}

private lemma transport {x y u v d b E : ℝ}
    (hy : 1 ≤ y) (hv : 1 ≤ v)
    (hu : |u-x| ≤ E) (hw : |v-y| ≤ E)
    (hs : |x-y+d-b/y| ≤ E) :
    |u-v+d-b/v| ≤ (3+|b|)*E := by
  have hp : 0 < y := by linarith
  have hq : 0 < v := by linarith
  have bb : |b/y-b/v| ≤ |b| * E := by
    rw [show b/y-b/v=b*(v-y)/(y*v) by field_simp,
        abs_div, abs_of_pos (mul_pos hp hq), abs_mul]
    exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hy hv)).trans
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hu,abs_le.mp hw,abs_le.mp hs,abs_le.mp bb]

/-- The extension is used solely to run the induction. -/
def extension (Z R : F.Readings) (A : ℝ) : F.Readings :=
  fun N v i u => if |R N v i u-Z N v i u| ≤ A/F.grid i^2 then R N v i u else Z N v i u

lemma Attached.realized (a : F.Attached Z R A) :
    ∀ᶠ m : ℕ in atTop, ∃ t : ℕ, m ≤ t ∧ ∀ N v, t ≤ N → ∀ T : Trail (F.levels N) v,
      Competes (F.R N) v N m T → ∀ i, t ≤ i → i ≤ N →
        extension Z R A N v i (T i) = R N v i (T i) := by
  filter_upwards [a] with m hm
  obtain ⟨t,ht,hr⟩ := hm
  exact ⟨t,ht,fun N v h T c i hi hj => if_pos (hr N v h T c i hi hj)⟩

lemma grid_pos (F : PrefixFamily p L) (hG : G.Simple) (i : ℕ) : 1 < F.grid i := by
  have := positive hG F.large
  exact F.bar_gt.trans_le (le_add_of_nonneg_right (by positivity))

lemma grid_mono (F : PrefixFamily p L) (hG : G.Simple) : StrictMono F.grid := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [F.next]
  exact lt_add_of_pos_right _ (positive hG F.large)

/-- Stability under the pointwise perturbation. No assumption is imposed
on R in this lemma. Agreement follows separately from Attached.realized. -/
theorem LocalBounds.extend (hG : G.Simple) (u : F.LocalBounds Z q W A s)
    (R : F.Readings) :
    ∃ r : ℕ, F.LocalBounds (extension Z R A) q W ((3+|q*rise G L|)*A) r := by
  let d := rise G L
  let B := (3+|q*d|)*A
  let V := extension Z R A
  have ha := u.nonneg
  have hb : 2*A ≤ B := by unfold B; nlinarith [abs_nonneg (q*d)]
  have he (N v i : ℕ) (z : Rep G ((F.levels N).S.side i v)) :
      |V N v i z-Z N v i z| ≤ A/F.grid i^2 := by
    unfold V extension
    split
    · assumption
    rw [sub_self,abs_zero]
    positivity
  have small (i : ℕ) : A/F.grid i^2 ≤ A/F.grid i ∧ A/F.grid i ≤ A := by
    have := F.grid_pos hG i
    exact ⟨div_le_div_of_nonneg_left ha (by linarith) (by nlinarith),div_le_self ha this.le⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((F.above hG).eventually_ge_atTop (4*A+2))
  refine ⟨max s n,by positivity,?_,?_,?_⟩
  · intro N v k T hk h i hi hj
    have H := u.close N v k T ((le_max_left ..).trans hk) h i hi hj
    have J := (he N v i (T i)).trans ((small i).1.trans (small i).2)
    change |V N v i (T i)-(T i).beta| ≤ B
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp H,abs_le.mp J])
  · intro N v k T hk h hN
    have H := u.top N v k T ((le_max_left ..).trans hk) h hN
    have J := (he N v N (T N)).trans (small N).1
    have hp : 0 < F.grid N := lt_trans zero_lt_one (F.grid_pos hG N)
    have h₀ : A/F.grid N+A/F.grid N ≤ B/F.grid N := by
      rw [← add_div,← two_mul]
      exact div_le_div_of_nonneg_right hb hp.le
    change |V N v N (T N)-(T N).beta-W| ≤ B/F.grid N
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp H,abs_le.mp J])
  intro N v k T hk h i hi hj
  have sk := (le_max_left ..).trans hk
  have H := u.step N v k T sk h i hi hj
  have J := he N v (i+1) (T (i+1))
  have inn : n ≤ i+1 := by omega
  have large := hn _ inn
  have lower : F.grid (i+1)/2 ≤ (T (i+1)).beta := by
    rw [show F.grid (i+1) = Ht (F.levels N) (i+1) from (F.hat N _ hj).symm]
    exact (h.prices _ (by omega) hj).2.1
  have U := u.close N v k T sk h (i+1) (by omega) hj
  have lo : 1 ≤ Z N v (i+1) (T (i+1)) := by linarith [abs_le.mp U]
  have lo' : 1 ≤ V N v (i+1) (T (i+1)) := by
    have jj := J.trans ((small _).1.trans (small _).2)
    linarith [abs_le.mp U,abs_le.mp jj]
  have hj' : A/F.grid (i+1)^2 ≤ A/F.grid i^2 := by
    have hp : 0 < F.grid i := lt_trans zero_lt_one (F.grid_pos hG i)
    exact div_le_div_of_nonneg_left ha (by positivity)
      (pow_le_pow_left₀ hp.le ((F.grid_mono hG) (Nat.lt_succ_self _)).le 2)
  rw [mul_div_assoc (3+|q*rise G L|)]
  exact transport lo lo' (he N v i (T i)) (J.trans hj') H

end YM.HS.PrefixFamily
