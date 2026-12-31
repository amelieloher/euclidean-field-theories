import Attach

/-!
Numerical conclusion including the actual native trajectory, after
an arbitrary but fixed buffer for measurements. The two analytic premises
of measured_flow concern only segments that already exist.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS.PrefixFamily

open Filter Lattice RG RG.Supply RG.Shoot Fixed
open scoped Topology

variable {G : Gauge} {p : Sheet G} {L : Side} (F : PrefixFamily p L)

/-- One finite-factor step, including the explicit remainder in g. -/
def Increment (q d C x y : ℝ) : Prop :=
  d/2 ≤ y-x ∧ y-x ≤ 2*d ∧ |x-y+d-q*d/y| ≤ 64*C/y^2 ∧
  |g x - g y - d/2*g y^3 - (3*d^2/8-q*d/2)*g y^5| ≤ stepBound d (q*d) (64*C)*g y^7

/-- N is fixed before v. The extra coarser levels through m are retained.
The readings on the stated interval use R, including the fine endpoint. -/
def Flow (R : F.Readings) (q W C : ℝ) (m t : ℕ) (β : ℝ) : Prop :=
  let d := rise G L
  ∃ N : ℕ, t ≤ N ∧ (∀ i, t ≤ i → i < N → Y q (F.grid i) < β) ∧
    β ≤ Y q (F.grid N) ∧ ∀ v, ∃ T : Trail (F.levels N) v,
      let z := fun i => R N v i (T i)
      Competes (F.R N) v N m T ∧ (T N).beta = β ∧
      (∀ i, i ≤ N → ((F.levels N).S.side i v).val = 4*(F.M+v+1)*L.val^i) ∧
      |z N - β - W| ≤ C/F.grid N ∧
      (∀ i, t ≤ i → i ≤ N → F.grid i/4 ≤ z i ∧ z i ≤ 4*F.grid i ∧
        |z i - (T i).beta| ≤ C ∧ |z i - Y q (F.grid i)| ≤ 13*C ∧
        |D q (z i) - D q β - W + ((N-i:ℕ):ℝ)*d| ≤ C/F.grid i) ∧
      (∀ i, t ≤ i → i < N → Increment q d C (z i) (z (i+1))) ∧
      (∀ w, max (Y q (F.grid m)) (Y q (F.grid t))+13*C ≤ w → w < z N →
        ∃ i, t ≤ i ∧ i < N ∧ z i ≤ w ∧ (∀ j, i < j → j ≤ N → w < z j) ∧
          |((N-i:ℕ):ℝ)*d - (D q β - D q w + W)| ≤ C/F.grid i + 2*d + 3*C)

variable {F} {Z R : F.Readings} {q W A : ℝ} {s : ℕ}

private lemma step_real {H I x y d C q A : ℝ}
    (hd : 0 < d) (hc : 1 ≤ C) (hca : A ≤ C) (hcd : d ≤ C)
    (hn : 100*C ≤ H) (hi : I = H+d) (hy : I/4 ≤ y) (hu : y ≤ 4*I)
    (l : d/2 ≤ y-x) (r : y-x ≤ 2*d)
    (e : |x-y+d-q*d/y| ≤ A/H^2) :
    Increment q d C x y := by
  have hp : 0 < H := by linarith
  have yp : 1 ≤ y := by linarith
  have yc : 0 < y := by linarith
  have hh : y^2 ≤ 64*H^2 := by nlinarith [show y ≤ 8*H by linarith]
  have z : |x-y+d-q*d/y| ≤ 64*C/y^2 := by
    refine e.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C*(64*H^2) := mul_le_mul hca hh (sq_nonneg _) (by linarith)
      _ = _ := by ring
  exact ⟨l,r,z,quintic hd (by linarith) yp (by linarith) l r z⟩

private theorem run (hG : G.Simple) (u : F.LocalBounds Z q W A s)
    (same : ∀ᶠ m : ℕ in atTop, ∃ t : ℕ, m ≤ t ∧
      ∀ N v, t ≤ N → ∀ T : Trail (F.levels N) v, Competes (F.R N) v N m T →
        ∀ i, t ≤ i → i ≤ N → Z N v i (T i) = R N v i (T i)) :
    ∃ C : ℝ, 1 ≤ C ∧ rise G L ≤ C ∧ |W| ≤ C ∧ ∃ m t : ℕ, m ≤ t ∧ ∀ᶠ β : ℝ in atTop, F.Flow R q W C m t β := by
  let d := rise G L
  let C := bound q d A W
  have hd : 0 < d := positive hG F.large
  have ha := u.nonneg
  have hs := multiples (q:=q) (W:=W) hd ha
  have hc : 1 ≤ C := hs.1
  have hca : A ≤ C := hs.2.2.2.1
  have hcd : d ≤ C := hs.2.1
  have hct : tail q d A ≤ C := hs.2.2.2.2.2
  obtain ⟨m,controls,sm,t,mt,agree⟩ := ((u.budget hG).and
    ((eventually_ge_atTop s).and same)).exists
  let V : WeakFamily G m F.M F.bar q d W C :=
    ⟨F.levels,F.R,Z, fun _ i => A/F.grid i^2, fun _ i => tail q d A/F.grid i,
      F.ready,F.hat,F.periods,controls⟩
  have high (i : ℕ) (hi : m ≤ i) : 100*C+10*|q*Real.log (F.grid i)| ≤ F.grid i := by
    have H := (controls i 0 hi).high i hi le_rfl
    rw [show Ht (F.levels i) i = F.grid i from F.hat i i le_rfl] at H
    exact H.2
  refine ⟨C,hc,hcd,hs.2.2.2.2.1,m,t,mt,?_⟩
  filter_upwards [eventually_gt_atTop (2*F.grid t)] with β large
  have past (i : ℕ) (hi : m ≤ i) (it : i ≤ t) : Y q (F.grid i) < β := by
    have h := high i hi
    have h' := (F.grid_mono hG).monotone it
    unfold Y
    linarith [neg_le_abs (q*Real.log (F.grid i)),abs_nonneg (q*Real.log (F.grid i))]
  obtain ⟨N,mN,first,last,cell⟩ := V.cell (past m le_rfl mt)
  have tN : t ≤ N := by
    by_contra! h
    exact (past N mN h.le).not_ge last
  refine ⟨N,tN,fun i hi h => first i (mt.trans hi) h,last,?_⟩
  intro v
  have ctl := controls N v mN
  have eq (i : ℕ) (hi : i ≤ N) : Ht (F.levels N) i = F.grid i := F.hat N i hi
  change |β-Y q (F.grid N)| ≤ 2*d at cell
  rw [← eq _ le_rfl] at cell
  obtain ⟨T,trial,top⟩ := Fixed.realize (F.ready N) ctl mN cell
  let z (i : ℕ) := Z N v i (T i)
  have id (i : ℕ) (hi : t ≤ i) (hj : i ≤ N) : R N v i (T i) = z i :=
    (agree N v tN T trial i hi hj).symm
  have init : |(T N).beta-Y q (Ht (F.levels N) N)| ≤ 2*d := by rw [top]; exact cell
  have pr (i : ℕ) (hi : m ≤ i) (hj : i ≤ N) : |z i-Y q (F.grid i)| ≤ 13*C := by
    rw [← eq i hj]
    exact Fixed.profile ctl le_rfl trial init hi hj
  have sz (i : ℕ) (hi : m ≤ i) (hj : i ≤ N) :
      F.grid i/4 ≤ z i ∧ z i ≤ 4*F.grid i := by
    rw [← eq i hj]
    exact Fixed.size ctl le_rfl trial hi hj
  have gpos (i : ℕ) : 0 < F.grid i := lt_trans zero_lt_one (F.grid_pos hG i)
  refine ⟨T,trial,top,fun i h => F.side N i v h,?_,?_,?_,?_⟩
  all_goals dsimp only
  · rw [id N tN le_rfl,← top]
    exact (u.top _ _ _ _ sm trial mN).trans (div_le_div_of_nonneg_right hca (gpos _).le)
  · intro i hi hj
    rw [id i hi hj]
    have hm := mt.trans hi
    have h := sz i hm hj
    refine ⟨h.1,h.2,ctl.close _ T le_rfl trial i hm hj,pr i hm hj,?_⟩
    have est := Fixed.integrated ctl le_rfl trial hm hj
    rw [top, Fixed.length ctl hm hj] at est
    exact est.trans (div_le_div_of_nonneg_right hct (gpos _).le)
  · intro i hi hj
    rw [id i hi hj.le,id (i+1) (Nat.le_succ_of_le hi) hj]
    have hm := mt.trans hi
    have sz' := sz (i+1) (Nat.le_succ_of_le hm) hj
    have ss := Fixed.slope ctl trial hm hj
    have h₀ : 100*C ≤ F.grid i := by linarith [high i hm,abs_nonneg (q*Real.log (F.grid i))]
    exact step_real hd hc hca hcd h₀ (F.next i) sz'.1 sz'.2 ss.1 ss.2
      (ctl.measured _ T le_rfl trial i hm hj)
  intro w lo up
  rw [id N tN le_rfl] at up
  have small : z m ≤ w := by
    linarith [abs_le.mp (pr m le_rfl mN),le_max_left (Y q (F.grid m)) (Y q (F.grid t))]
  have mid : z t ≤ w := by
    linarith [abs_le.mp (pr t mt tN),le_max_right (Y q (F.grid m)) (Y q (F.grid t))]
  obtain ⟨i,_,hN,hw,hbefore,hb⟩ := Fixed.crosses ctl trial mN small up
  have ti : t ≤ i := le_of_not_gt (fun h => mid.not_gt (hbefore t h tN))
  rw [top] at hb
  refine ⟨i,ti,hN,by rw [id i ti hN.le]; exact hw,?_,?_⟩
  · intro j hij hj
    rw [id j (ti.trans hij.le) hj]
    exact hbefore j hij hj
  exact hb.trans (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_right hct (gpos i).le) _) _)

/-- Derive the entire trajectory and first crossing for the genuine observable
from the three local bounds on the auxiliary reading and a buffered comparison.
In particular no summable tail, intermediate coupling profile, or global
existence of a trajectory at the prescribed input is assumed. -/
theorem measured_flow (hG : G.Simple) (u : F.LocalBounds Z q W A s) (a : F.Attached Z R A) :
    ∃ C : ℝ, 1 ≤ C ∧ rise G L ≤ C ∧ |W| ≤ C ∧ ∃ m t : ℕ, m ≤ t ∧ ∀ᶠ β : ℝ in atTop, F.Flow R q W C m t β := by
  obtain ⟨r,h⟩ := u.extend hG R
  exact run hG h a.realized

#print axioms measured_flow

end YM.HS.PrefixFamily
