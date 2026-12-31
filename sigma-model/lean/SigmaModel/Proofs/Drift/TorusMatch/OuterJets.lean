module

public import SigmaModel.Statements.Drift.FormalJets
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Statements.Step.Formal
import SigmaModel.Proofs.Tools.Jet.Products

/-!
# Outer coefficient sums and common-chart derivatives, L2231–L2241

The estimates below transfer an absolute coefficient bound to a tensor entry
bound without a factor depending on the number of external sites.
The finite support argument adapts Step/Evaluation/FiniteJets.lean in sigma-model.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical LiftFlatScore

private theorem monomial_finite {A : Type} (S : Finset A) (k : ℕ) :
    {m : A →₀ ℕ | m.support ⊆ S ∧ ∀ a, m a ≤ k}.Finite := by
  let T := {m : A →₀ ℕ | m.support ⊆ S ∧ ∀ a, m a ≤ k}
  let f (m : T) (a : S) : Fin (k + 1) :=
    ⟨m.val a, Nat.lt_succ_of_le (m.property.2 a)⟩
  have hf : Function.Injective f := by
    intro m m' he
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ S
    · exact congrArg Fin.val (congrFun he ⟨a, ha⟩)
    · have hm : a ∉ m.val.support := fun h => ha (m.property.1 h)
      have hm' : a ∉ m'.val.support := fun h => ha (m'.property.1 h)
      rw [Finsupp.notMem_support_iff.mp hm, Finsupp.notMem_support_iff.mp hm']
  let : Finite T := Finite.of_injective f hf
  exact Set.toFinite T

private theorem exponent_le_degree {A : Type} (m : A →₀ ℕ) (a : A) :
    m a ≤ m.sum (fun _ k => k) := by
  by_cases ha : a ∈ m.support
  · exact Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) ha
  · rw [Finsupp.notMem_support_iff.mp ha]
    exact Nat.zero_le _

/-- An outer series at bounded degree has only finitely many nonzero
coefficients if the external site set is finite. The noise carrier may be infinite. -/
theorem outer_finite_support {X Y : Type} [Fintype Y] {k : ℕ} {F : Gram X Y}
    (hF : Gram.IsOuterLe F k) : (Function.support (MvPowerSeries.coeff (R := ℝ)
      (σ := Sym2 (Leg X Y)) · F)).Finite := by
  let S : Finset (Sym2 (Leg X Y)) := Finset.univ.image fun p : Y × Y =>
    s(Leg.out p.1, Leg.out p.2)
  apply (monomial_finite S k).subset
  intro m hm
  have hm' : MvPowerSeries.coeff m F ≠ 0 := hm
  refine ⟨?_, fun a => (exponent_le_degree m a).trans (hF m hm').2⟩
  intro a ha
  obtain ⟨y,z,hyz⟩ := (hF m hm').1 a ha
  exact Finset.mem_image.mpr ⟨(y,z), Finset.mem_univ _, hyz.symm⟩

private theorem outer_letter_jet {X Y : Type} [Fintype Y] {d r : ℕ}
    (x y : Y) :
    LiftFlatScore.JetAt r (fun v : Y → Amb d =>
      letterEval (legValue (EuclideanSpace.single 0 1 : Amb (d+1))
        (fun z => WithLp.toLp 2 (Fin.cons 0 (fun i => v z i))) 0)
        s(Leg.out (X := X) x, Leg.out y)) 0 (2^r) := by
  have he (v : Y → Amb d) :
      letterEval (legValue (EuclideanSpace.single 0 1 : Amb (d+1))
        (fun z => WithLp.toLp 2 (Fin.cons 0 (fun i => v z i))) 0)
        s(Leg.out (X := X) x, Leg.out y) = inner ℝ (v x) (v y) := by
    simp [letterEval, legValue, PiLp.inner_apply, Fin.sum_univ_succ]
  simp_rw [he]
  have h (z : Y) : LiftFlatScore.JetAt r (fun v : Y → Amb d => v z) 0 1 := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) z
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa only [L, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm v z
    exact (JetAt.linear L 0).mono (by simpa using hL)
  simpa using (h x).inner (h y)

private theorem jet_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {f : E → ℝ} {x : E} {B : ℝ} (h : LiftFlatScore.JetAt r f x B) (n : ℕ) :
    LiftFlatScore.JetAt r (fun y => f y ^ n) x ((2^r * B)^n) := by
  induction n with
  | zero => simpa using JetAt.const r (1 : ℝ) x
  | succ n ih =>
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using ih.mul h

private theorem outer_monomial_jet {X Y : Type} [Fintype Y] {d r k : ℕ}
    (m : Sym2 (Leg X Y) →₀ ℕ)
    (hm : ∀ s ∈ m.support, ∃ x y, s = s(Leg.out x, Leg.out y))
    (hk : m.sum (fun _ n => n) ≤ k) :
    LiftFlatScore.JetAt r (fun v : Y → Amb d =>
      m.prod fun s n => (letterEval (legValue (EuclideanSpace.single 0 1 : Amb (d+1))
        (fun z => WithLp.toLp 2 (Fin.cons 0 (fun i => v z i))) 0) s)^n) 0
      ((max 1 (k : ℝ))^r * ((2 : ℝ)^r * 2^r)^k) := by
  let f (s : Sym2 (Leg X Y)) (v : Y → Amb d) :=
    letterEval (legValue (EuclideanSpace.single 0 1 : Amb (d+1))
      (fun z => WithLp.toLp 2 (Fin.cons 0 (fun i => v z i))) 0) s
  have h (s : Sym2 (Leg X Y)) (hs : s ∈ m.support) :
      LiftFlatScore.JetAt r (fun v => f s v ^ m s) 0 (((2 : ℝ)^r * 2^r)^(m s)) := by
    obtain ⟨x,y,rfl⟩ := hm s hs
    exact jet_pow (outer_letter_jet x y) _
  have hp := Tools.jetAt_finset_prod m.support h
  change LiftFlatScore.JetAt r (fun v => ∏ s ∈ m.support, f s v ^ m s) 0 _
  apply hp.mono
  rw [Finset.prod_pow_eq_pow_sum]
  have hc : m.support.card ≤ k := by
    calc
      m.support.card = ∑ s ∈ m.support, 1 := by simp
      _ ≤ m.sum (fun _ n => n) :=
        Finset.sum_le_sum fun s hs => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
      _ ≤ k := hk
  have hbase : (1 : ℝ) ≤ 2^r * 2^r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (by exact_mod_cast hc)) r
  · exact pow_le_pow_right₀ hbase hk
  · positivity
  · positivity

/-- For a bounded-degree outer series the ordinary jet at alignment is
bounded by a constant times its absolute coefficient sum. -/
theorem outer_eval_jet {X Y : Type} [Fintype Y] {d r k : ℕ} {F : Gram X Y}
    (hF : Gram.IsOuterLe F k) :
    LiftFlatScore.JetAt r (driftEvalFormalOuter F : (Y → Amb d) → ℝ) 0
      (((max 1 (k : ℝ))^r * ((2 : ℝ)^r * 2^r)^k) *
        ∑' m, |MvPowerSeries.coeff m F|) := by
  let S := (outer_finite_support hF).toFinset
  let f (m : Sym2 (Leg X Y) →₀ ℕ) (v : Y → Amb d) :=
    MvPowerSeries.coeff m F * m.prod fun s n =>
      (letterEval (legValue (EuclideanSpace.single 0 1 : Amb (d+1))
        (fun z => WithLp.toLp 2 (Fin.cons 0 (fun i => v z i))) 0) s)^n
  let C : ℝ := (max 1 (k : ℝ))^r * ((2 : ℝ)^r * 2^r)^k
  have hzero (m : Sym2 (Leg X Y) →₀ ℕ) (hm : m ∉ S) :
      MvPowerSeries.coeff m F = 0 := by
    by_contra hz
    exact hm (Set.Finite.mem_toFinset _ |>.mpr hz)
  have he (v : Y → Amb d) : driftEvalFormalOuter F v = ∑ m ∈ S, f m v := by
    unfold driftEvalFormalOuter Gram.eval
    apply tsum_eq_sum
    intro m hm
    simp [hzero m hm]
  have hb (m : Sym2 (Leg X Y) →₀ ℕ) (hm : m ∈ S) :
      LiftFlatScore.JetAt r (f m) 0 (|MvPowerSeries.coeff m F| * C) := by
    have hn : MvPowerSeries.coeff m F ≠ 0 := (Set.Finite.mem_toFinset _ |>.mp hm)
    have hj := outer_monomial_jet (d := d) (r := r) m (hF m hn).1 (hF m hn).2
    simpa only [f, C, Real.norm_eq_abs, smul_eq_mul] using hj.smul (MvPowerSeries.coeff m F)
  rw [funext he]
  have hv := LiftFlatScore.JetAt.sum S hb
  convert hv using 1
  rw [tsum_eq_sum (s := S) (fun m hm => by rw [hzero m hm, abs_zero]),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end SigmaModel.DriftTorusMatch
