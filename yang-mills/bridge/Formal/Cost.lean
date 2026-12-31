import Energy

/-!
The actual log-density contrast divided by its finite-field normalization.
The proof uses only value bounds on the regular part.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Lattice Wilson RG Finset Native
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {m : Side} {u : G.El}

lemma clean (hu : u^m.val=1) {t : ℝ} (ht : G.chord u ≤ t) :
    flags t (field (G:=G) m u) = ∅ := by
  obtain ⟨q,v,hv,h,-⟩ := channels hu 1
  have he : pull 1 0 (field (G:=G) m u) = field m u := by
    rw [pull_one]
    funext e
    simp [translate]
  rw [← he]
  exact h.flagless (by rcases hv with a|a <;> simpa [a] using ht)

theorem one_field (G : Gauge) (m : Side) : field (G:=G) m 1 = 1 := by
  funext e
  simp [field,shear]

lemma flat {p : BudgetPoint} (G : Gauge) (m : Side) :
    flags p.threshold (1 : Config G m) = ∅ := by
  rw [← one_field G m]
  exact clean (one_pow _) (by rw [Gauge.chord_one]; exact p.threshold_pos.le)

variable {c : Clip} {p : BudgetPoint} {R : PathData G} {σ C Λ δ w : ℝ}
    {A : Activities G m} {r : Rep G m}

lemma paths_zero (hR : R.Bounds c σ C Λ) (p : BudgetPoint) {β : ℝ} (hb : 0 ≤ β) :
    R.inChannels c p β (1 : Config G m) = 0 := by
  have e := even_channels (m:=m) (u:=(1:G.El)) (one_pow _) (p:=p)
    (by rw [Gauge.chord_one]; exact p.threshold_pos.le) hR hb
  simp [weight,one_field] at e
  linarith

lemma regular_zero (hA : A.Valid p δ w) : A.additive p 1 = 0 := by
  unfold Activities.additive
  rw [← tsum_zero (β:=ℕ) (α:=ℝ)]
  apply tsum_congr
  intro i
  have hx : Healthy p.threshold (A.reg i).support (1 : Config G m) :=
    by simp only [Healthy,flat G m (p:=p),Finset.disjoint_empty_right]
  rw [Activities.regularOccurrence,masked_eq _ _ _ _ hx,hA.regular.at_flat]

lemma regular_bound (hA : A.Valid p δ w) {V : Config G m} (hv : flags p.threshold V = ∅) :
    |A.additive p V| ≤ volume m * δ := by
  obtain ⟨b,hb,hc⟩ := hA.boundE
  let charge (x : Site m) (i : ℕ) :=
    if (A.reg i).site=x then p.mass (A.reg i).support (b i) else 0
  have hc' (x : Site m) (_ : x ∈ univ) : Summable (charge x) := (hc x).2.1
  have H := summable_sum hc'
  have bound (i : ℕ) : ‖A.regularOccurrence p i V‖ ≤ ∑ x, charge x i := by
    have hh : Healthy p.threshold (A.reg i).support V := by simp [Healthy,hv]
    rw [Activities.regularOccurrence,masked_eq _ _ _ _ hh]
    simp only [charge,sum_ite_eq,mem_univ,if_true]
    exact ((hb i).2 V hh [] (Nat.zero_le _) (by simp)).trans (p.loMass _ _ (hb i).1)
  have he := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound H
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm he).trans ((he.tsum_le_tsum bound H).trans ?_)
  rw [Summable.tsum_finsetSum hc']
  simpa only [sum_const,card_univ,nsmul_eq_mul,volume] using
    sum_le_sum (s:=univ) (f:=fun x => ∑' i, charge x i) (fun x _ => (hc x).2.2)

def density (r : Rep G m) (V : Config G m) := r.eval V / Native.mass r

def logRatio (f : Config G m → ℝ) (u : G.El) :=
  Real.log (f 1 / f (field m u))

def stiffness (f : Config G m → ℝ) (c : Clip) (u : G.El) :=
  (logRatio f u + logRatio f u⁻¹)/(volume m * weight (G:=G) c u)

lemma identity (g : Genuine r) (h : r.Lawful σ C Λ δ w) (hb : 0 ≤ r.beta)
    (hu : u^m.val=1) (ht : G.chord u ≤ r.p.threshold) :
    logRatio (density r) u = r.path.inChannels r.clip r.p r.beta (field m u) +
       r.activities.additive r.p (field m u) := by
  have h0 := flat (p:=r.p) G m
  have h1 := clean hu ht
  rw [logRatio,density,density,div_div_div_cancel_right₀ g.mass_pos.ne',
    Rep.eval,Rep.eval,Activities.gas_one _ _ h0,Activities.gas_one _ _ h1,mul_one,mul_one,
    ← Real.exp_sub,Real.log_exp,Rep.exponent,Rep.exponent,paths_zero h.paths _ hb,regular_zero h.labels]
  ring

theorem contrast (g : Genuine r) (h : r.Lawful σ C Λ δ w) (hb : 0 ≤ r.beta)
    (hu : u^m.val=1) (ht : G.chord u ≤ r.p.threshold) :
    |logRatio (density r) u + logRatio (density r) u⁻¹ -
        r.beta * volume m * weight (G:=G) r.clip u| ≤
      volume m * (2*r.beta * (C * G.chord u^4) + 2*δ) := by
  have hi : u⁻¹^m.val=1 := by rw [inv_pow,hu,inv_one]
  have ht' : G.chord u⁻¹ ≤ r.p.threshold := by rwa [Gauge.chord_inv]
  rw [identity g h hb hu ht,identity g h hb hi ht']
  have a := abs_le.mp (even_channels hu ht h.paths hb)
  have b := abs_le.mp (regular_bound h.labels (clean hu ht))
  have d := abs_le.mp (regular_bound h.labels (clean hi ht'))
  rw [abs_le]
  constructor <;> linarith

/-- This quantity is obtained from the probability density and the known
stage alone. The absolute error is small even on very large tori. -/
theorem estimate (g : Genuine r) (h : r.Lawful σ C Λ δ w) (hb : 0 ≤ r.beta)
    (hu : u^m.val=1) (ht : G.chord u ≤ r.p.threshold)
    (pos : 0 < G.chord u) {ε : ℝ} (he : 0 ≤ ε)
    (bound : 2*r.beta * (C * G.chord u^4) + 2*δ ≤ ε * (r.clip.direct * G.chord u^2)) :
    |stiffness (density r) r.clip u - r.beta| ≤ ε := by
  have hw := weight_ge h.paths u
  have hp := mul_pos (volume_pos m) ((mul_pos r.clip.quadratic_pos (sq_pos_of_pos pos)).trans_le hw)
  rw [stiffness,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ r.beta,← mul_assoc r.beta]
  exact (contrast g h hb hu ht).trans (by
    rw [mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left hw he)) (volume_pos m).le)

#print axioms estimate

end YM.HS.Flux
