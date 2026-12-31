module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Torus.Torus03

/-!
# l.fixedfield (i), helper: torus sums as sums over centred representatives in `ℤ⁴`

`cLiftPt` takes the coordinates of least absolute value. A finite sum over the torus is the sum over `ℤ⁴`
of the terms at the representatives (`sum_eq_tsum_section`); every point of `ℤ⁴` is eventually its own
representative (`eventually_cLiftPt`). Torus distances from the representatives bound `ℤ⁴` distances
(`pdist_le_pdist_proj`). (The coarse cell of a projection, `cellT_proj`, is in `YMFlow.Lib.Critical.XM3`.)
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

/-- The centred lift of a torus link. -/
def cLiftLink {L : ℕ+} (e : Link (Torus L)) : Link ℤ := (Lib.Torus.lft e.1, e.2)

theorem projLink_cLiftLink {L : ℕ+} (e : Link (Torus L)) : projLink L (cLiftLink e) = e := by
  simp [projLink, cLiftLink, Lib.Torus.proj_lft]

/-- **A finite sum as a sum over representatives.** -/
theorem sum_eq_tsum_section {T X : Type*} [Fintype T] [DecidableEq X] (σ : T → X) (π : X → T) (h : ∀ t, π (σ t) = t)
    (F : T → ℝ) : ∑ t, F t = ∑' x, if σ (π x) = x then F (π x) else 0 := by
  have hinj : Function.Injective σ := fun a b hab => by rw [← h a, ← h b, hab]
  rw [tsum_eq_sum (s := Finset.univ.image σ) fun x hx => ?_,
    Finset.sum_image fun a _ b _ hab => hinj hab]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [h t, if_pos rfl]
  · rw [if_neg]
    intro hx'
    exact hx (Finset.mem_image.2 ⟨π x, Finset.mem_univ _, hx'⟩)

theorem cLift_coord {L : ℕ+} (y : ℤ) (h1 : -(L : ℤ) < y * 2) (h2 : y * 2 ≤ L) :
    ((y : ZMod (L : ℕ))).valMinAbs = y :=
  YMFlow.Lib.Torus.valMinAbs_intCast_of_mem y h1 h2

theorem cLiftPt_proj_of {L : ℕ+} (x : Pt ℤ) (hx : ∀ k, 2 * |x k| < L) : Lib.Torus.lft (proj L x) = x := by
  funext k
  have := hx k
  have h1 := neg_abs_le (x k)
  have h2 := le_abs_self (x k)
  exact cLift_coord (x k) (by linarith) (by linarith)

theorem eventually_cLiftPt (x : Pt ℤ) {ι : Type*} {l : Filter ι} {L : ι → ℕ+}
    (hL : Tendsto (fun i => ((L i : ℕ) : ℝ)) l atTop) : ∀ᶠ i in l, Lib.Torus.lft (proj (L i) x) = x := by
  have hev : ∀ᶠ i in l, ∀ k, (2 * |(x k : ℝ)|) < ((L i : ℕ) : ℝ) :=
    Filter.eventually_all.2 fun k => hL.eventually (eventually_gt_atTop _)
  refine hev.mono fun i hi => cLiftPt_proj_of x fun k => ?_
  have := hi k
  have h' : ((2 * |x k| : ℤ) : ℝ) < (((L i : ℕ) : ℤ) : ℝ) := by push_cast; exact this
  exact_mod_cast h'

theorem cLiftPt_bound {L : ℕ+} (x : Pt (Torus L)) (k : Dir) :
    -(L : ℤ) < Lib.Torus.lft x k * 2 ∧ Lib.Torus.lft x k * 2 ≤ L := by
  have h := ZMod.valMinAbs_mem_Ioc (x k)
  exact ⟨h.1, h.2⟩

/-- `|d| ≤ |d mod L| + 2R` when `2|d| ≤ L + 2R`. -/
theorem natAbs_le_cabs (L : ℕ+) (d : ℤ) {R : ℤ} (hR : 0 ≤ R) (hd : 2 * |d| ≤ L + 2 * R) :
    |d| ≤ ((CoordAbs.cabs ((d : ℤ) : Torus L) : ℕ) : ℤ) + 2 * R := by
  set v := ((d : ZMod (L : ℕ))).valMinAbs with hv
  have hc : ((CoordAbs.cabs ((d : ℤ) : Torus L) : ℕ) : ℤ) = |v| := by
    show (((ZMod.valMinAbs ((d : ℤ) : ZMod (L : ℕ))).natAbs : ℕ) : ℤ) = _
    rw [Int.natCast_natAbs]
  rw [hc]
  have hb := ZMod.valMinAbs_mem_Ioc ((d : ZMod (L : ℕ)))
  have hv1 : -(L : ℤ) < v * 2 := hb.1
  have hv2 : v * 2 ≤ L := hb.2
  have hdvd : ((L : ℕ) : ℤ) ∣ d - v := by
    have : ((v : ℤ) : ZMod (L : ℕ)) = ((d : ℤ) : ZMod (L : ℕ)) := ZMod.coe_valMinAbs _
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub v d (L : ℕ)).1 this
  by_cases hlt : |d - v| < ((L : ℕ) : ℤ)
  · have h0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
    have : d = v := by linarith
    rw [← this]
    linarith
  · push Not at hlt
    have h1 := abs_sub (d) (v)
    have h2 : |v| * 2 ≤ L := by
      rw [← abs_two, ← abs_mul]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- **`ℤ⁴` distances from torus distances** for points whose coordinates differ by at most about `L/2`. -/
theorem pdist_le_pdist_proj (L : ℕ+) (a y : Pt ℤ) (R : ℕ) (h : ∀ k, 2 * |a k - y k| ≤ L + 2 * (R : ℤ)) :
    pdist a y ≤ pdist (proj L a) (proj L y) + 2 * R := by
  unfold pdist
  refine Finset.sup_le fun k _ => ?_
  have hc := natAbs_le_cabs L (a k - y k) (Nat.cast_nonneg R) (h k)
  have he : proj L a k - proj L y k = ((a k - y k : ℤ) : Torus L) := by simp [proj]
  have hs : CoordAbs.cabs (proj L a k - proj L y k) ≤
      Finset.univ.sup fun i => CoordAbs.cabs (proj L a i - proj L y i) :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (proj L a i - proj L y i)) (Finset.mem_univ k)
  rw [he] at hs
  show (a k - y k).natAbs ≤ _
  have : ((a k - y k).natAbs : ℤ) ≤
      (((Finset.univ.sup fun i => CoordAbs.cabs (proj L a i - proj L y i)) : ℕ) : ℤ) + 2 * (R : ℤ) := by
    rw [Int.natCast_natAbs]
    have hs' : ((CoordAbs.cabs ((a k - y k : ℤ) : Torus L) : ℕ) : ℤ) ≤
        (((Finset.univ.sup fun i => CoordAbs.cabs (proj L a i - proj L y i)) : ℕ) : ℤ) := by exact_mod_cast hs
    linarith
  exact_mod_cast this

end YMFlow.M2.Proofs.FixedField.P3
