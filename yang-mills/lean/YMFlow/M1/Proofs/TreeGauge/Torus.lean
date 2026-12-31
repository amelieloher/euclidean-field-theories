module

public import YMFlow.M1.Proofs.TreeGauge.Lists
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Gauge
import YMFlow.Lib.Misc.Misc01

/-!
# TreeGauge: links of a cube of a torus

A link of the cube `Y` of the torus of side `L > 4R` is `(o + z, i)` with `|z_α|, |z_α + δ_{αi}| ≤ R`,
and `z` is the representative of least absolute value of `e.1 - o`.
-/

public section

noncomputable section

namespace YMFlow.M1.TreeGauge

open YMFlow

variable {L : ℕ+}

theorem valMinAbs_cast (z : ℤ) (R : ℕ) (hz : |z| ≤ R) (hR : 4 * R < (L : ℕ)) :
    ((z : ZMod (L : ℕ))).valMinAbs = z := by
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp, ?_⟩
  rw [abs_le] at hz
  simp only [Set.mem_Ioc]
  omega

theorem linkOfCubeT_decomp (o : Pt (Torus L)) (R : ℕ) (hR1 : 1 ≤ R) (hR : 4 * R < (L : ℕ))
    (e : Link (Torus L)) (he : LinkOfCubeT o R e) :
    ∃ z : Pt ℤ, (∀ a, |z a| ≤ R) ∧ (∀ a, |(z + (unit e.2 : Pt ℤ)) a| ≤ R) ∧ e.1 = o + cst z ∧
      (∀ a, (e.1 a - o a).valMinAbs = z a) ∧
      ∀ a, (e.tgt a - o a).valMinAbs = (z + (unit e.2 : Pt ℤ)) a := by
  obtain ⟨⟨z0, hz0, h0⟩, ⟨z1, hz1, h1⟩⟩ := he
  have h0' : e.1 = o + cst z0 := h0
  have h1' : e.tgt = o + cst z1 := h1
  have h2 : o + cst (z0 + (unit e.2 : Pt ℤ)) = o + cst z1 := by
    rw [← h1', Link.tgt, h0', cst_add, cst_unit, add_assoc]
  have key : ∀ a, (z0 + (unit e.2 : Pt ℤ)) a = z1 a := by
    intro a
    have := congrFun h2 a
    simp only [Pi.add_apply, cst, add_right_inj] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    have hb := hz0 a
    have hb1 := hz1 a
    have hu : |(unit e.2 : Pt ℤ) a| ≤ 1 := by
      rw [Lib.Misc.unit_apply]
      split_ifs <;> simp
    rw [abs_le] at hb hb1 hu
    have h3 : |z1 a - (z0 a + (unit e.2 : Pt ℤ) a)| < (L : ℕ) := by
      rw [abs_lt]
      omega
    have := Int.eq_zero_of_abs_lt_dvd this h3
    simp only [Pi.add_apply] at this ⊢
    omega
  refine ⟨z0, hz0, fun a => by rw [key a]; exact hz1 a, h0', fun a => ?_, fun a => ?_⟩
  · have : e.1 a - o a = ((z0 a : ℤ) : ZMod (L : ℕ)) := by
      rw [h0']
      simp [cst]
    rw [this]
    exact valMinAbs_cast _ R (hz0 a) hR
  · have : e.tgt a - o a = ((z1 a : ℤ) : ZMod (L : ℕ)) := by
      rw [h1']
      simp [cst]
    rw [this, key a]
    exact valMinAbs_cast _ R (hz1 a) hR

theorem linkOfCubeT_of (o : Pt (Torus L)) (B : ℕ) (w : Pt ℤ) (k : Dir) (hw : ∀ a, |w a| ≤ B)
    (hw' : ∀ a, |(w + (unit k : Pt ℤ)) a| ≤ B) : LinkOfCubeT o B (o + cst w, k) := by
  refine ⟨⟨w, hw, rfl⟩, ⟨w + unit k, hw', ?_⟩⟩
  show o + cst w + unit k = o + cst (w + unit k)
  rw [cst_add, cst_unit, add_assoc]

theorem inCubeT_cst (o : Pt (Torus L)) (B : ℕ) (w : Pt ℤ) (hw : ∀ a, |w a| ≤ B) :
    InCubeT o B (o + cst w) := ⟨w, hw, rfl⟩

theorem torusTreeGauge_apply {N : ℕ} (o : Pt (Torus L)) (R : ℕ) (U : Field (Torus L) (SU N))
    (x : Pt (Torus L)) (z : Pt ℤ) (hz : ∀ a, (x a - o a).valMinAbs = z a)
    (hzR : ∀ a, |z a| ≤ R) : torusTreeGauge o R U x = pathProd U o z := by
  have : (fun a => (x a - o a).valMinAbs) = z := funext hz
  simp only [torusTreeGauge, this]
  rw [if_pos]
  intro a
  simpa using hzR a

end YMFlow.M1.TreeGauge
