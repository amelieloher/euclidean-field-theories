module

public import SigmaModel.Statements.Cal.SmoothingSteps
public import SigmaModel.Proofs.Cal.ConstantSupport
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Stiff.GluedGeometry.Patch

/-!
# Patches, retractions, the cutoff and the block averages, P2:L4889–4928 (for
`CalCancelLocalisation`)
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Cal

/-- Two sites at distance one are the two ends of a bond. -/
theorem exists_bond {R : ℕ} [NeZero R] (a b : Site R R) (h : siteDist a b = 1) :
    ∃ e : Bond R, (e.1 = a ∧ e.tip = b) ∨ (e.1 = b ∧ e.tip = a) := by
  have unit (u : ZMod R) (hu : u.valMinAbs.natAbs = 1) : u = 1 ∨ u = -1 := by
    have hc := u.coe_valMinAbs
    rcases Int.natAbs_eq_iff.mp hu with h1 | h1
    · left
      rw [← hc, h1]
      simp
    · right
      rw [← hc, h1]
      simp
  have zero (u : ZMod R) (hu : u.valMinAbs.natAbs = 0) : u = 0 := by
    rwa [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at hu
  have key : ∃ μ : Fin 2, b - a = step R R μ ∨ a - b = step R R μ := by
    unfold siteDist at h
    rcases Nat.add_eq_one_iff.mp h with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have e1 := zero _ h0
      refine ⟨1, ?_⟩
      rcases unit _ h1 with e2 | e2
      · right
        refine Prod.ext ?_ ?_
        · simpa [step] using e1
        · simpa [step] using e2
      · left
        refine Prod.ext ?_ ?_
        · have : b.1 - a.1 = 0 := by rw [← neg_sub, e1, neg_zero]
          simpa [step] using this
        · have : b.2 - a.2 = 1 := by rw [← neg_sub, e2, neg_neg]
          simpa [step] using this
    · have e2 := zero _ h0
      refine ⟨0, ?_⟩
      rcases unit _ h1 with e1 | e1
      · right
        refine Prod.ext ?_ ?_
        · simpa [step] using e1
        · simpa [step] using e2
      · left
        refine Prod.ext ?_ ?_
        · have : b.1 - a.1 = 1 := by rw [← neg_sub, e1, neg_neg]
          simpa [step] using this
        · have : b.2 - a.2 = 0 := by rw [← neg_sub, e2, neg_zero]
          simpa [step] using this
  obtain ⟨μ, h1 | h1⟩ := key
  · refine ⟨(a, μ), Or.inl ⟨rfl, ?_⟩⟩
    change a + step R R μ = b
    rw [← h1, add_sub_cancel]
  · refine ⟨(b, μ), Or.inr ⟨rfl, ?_⟩⟩
    change b + step R R μ = a
    rw [← h1, add_sub_cancel]

/-- A retraction into a patch turns small chords on the patch into small chords. -/
theorem chord_retract {R n : ℕ} [NeZero R] {P : Finset (Site R R)}
    {retr : Site R R → Site R R} (hin : ∀ z, retr z ∈ P)
    (hadj : ∀ z z', siteDist z z' = 1 → siteDist (retr z) (retr z') ≤ 1)
    {V : Config (Site R R) n} {κ : ℝ} (hκ : 0 ≤ κ)
    (hV : ∀ e : Bond R, e.1 ∈ P → e.tip ∈ P → chord V e ≤ κ) (e : Bond R) :
    chord (V ∘ retr) e ≤ κ := by
  change ‖(V (retr e.1) : Amb n) - V (retr e.tip)‖ ≤ κ
  have h1 : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0
  · rw [(Bg.PathGeometry.dist_zero_iff _ _).1 h0, sub_self, norm_zero]
    exact hκ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hadj _ _ h0) with h2 | h2
  · rw [(Bg.PathGeometry.dist_zero_iff _ _).1 h2, sub_self, norm_zero]
    exact hκ
  obtain ⟨e', ⟨q1, q2⟩ | ⟨q1, q2⟩⟩ := exists_bond _ _ h2
  · have h := hV e' (q1 ▸ hin _) (q2 ▸ hin _)
    unfold chord at h
    rwa [q1, q2] at h
  · have h := hV e' (q1 ▸ hin _) (q2 ▸ hin _)
    unfold chord at h
    rwa [q1, q2, norm_sub_rev] at h

/-- Fields with small chords are in the compact support. -/
theorem mem_levelSupport_of_chord {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules}
    (hr : r.Valid) (hD : r.ChainInput D) (i : Fin (s.J+1))
    (V : Level s true i) (hV : ∀ e, chord V e ≤ min r.t.ε (r.t.τ/2)) :
    V ∈ levelSupport D r.t true i := by
  let _ := s.levelNeZero hs true i
  have htv : r.t.Valid := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := htv.2.2.2.2.1
  refine CalConstantSupport.proof s hs D r hr hD true i V
    (fun e => (hV e).trans_lt ((min_le_right _ _).trans_lt (by linarith))) fun x => ?_
  have h0 : r.t.Ezero V x = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    split
    · rw [r.t.chordCut.one _ ((hV e).trans (min_le_left _ _)), sub_self, mul_zero]
    · rfl
  rw [Tests.χ, h0, zero_div]
  exact r.t.cut.one _ zero_le_one

section Cutoff

variable {s : Schedule} {hs : s.Valid} {l : ℕ} (S : SmoothTests s l) (χ : PassProfile 1 2)
  (i : Fin (s.J+1)) (x : s.LevelSite true i) (m : ℕ) (ε : ℝ)

/-- The product of the pass factors over the bonds of the patch. -/
private theorem pass_bounds (V : Level s true i) :
    letI := s.levelNeZero hs true i
    0 ≤ (∏ e ∈ (Finset.univ.filter fun e : Bond (s.sideAt true i) =>
        e.1 ∈ Compact.ball x m ∧ e.tip ∈ Compact.ball x m), χ.f (chord V e / ε)) ∧
      (∏ e ∈ (Finset.univ.filter fun e : Bond (s.sideAt true i) =>
        e.1 ∈ Compact.ball x m ∧ e.tip ∈ Compact.ball x m), χ.f (chord V e / ε)) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (χ.bounds _).1,
    Finset.prod_le_one₀ (fun _ _ => (χ.bounds _).1) fun _ _ => (χ.bounds _).2⟩

/-- On a patch with small chords the cutoff does nothing. -/
theorem cutoff_eq_f (hε : 0 < ε) (V : Level s true i)
    (hV : ∀ e : Bond (s.sideAt true i), e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m →
      chord V e ≤ ε) :
    S.cutoff hs χ i x m ε V = S.f i x V := by
  unfold SmoothTests.cutoff
  rw [Finset.prod_eq_one, one_smul]
  · unfold SmoothTests.remainder
    abel
  · intro e he
    rw [Finset.mem_filter] at he
    refine χ.one _ ((div_le_one hε).2 (hV e he.2.1 he.2.2))

/-- The cutoff is a convex combination of the test and its value at alignment. -/
theorem norm_cutoff_le {B : ℝ} (hb : ∀ V, ‖S.f i x V‖ ≤ B)
    (hc : ∀ e : Sph s.n, S.f i x (fun _ => e) = S.coeff i x • harmonic l (e : Amb s.n))
    (V : Level s true i) : ‖S.cutoff hs χ i x m ε V‖ ≤ B := by
  let _ := s.levelNeZero hs true i
  unfold SmoothTests.cutoff SmoothTests.remainder
  set p := ∏ e ∈ (Finset.univ.filter fun e : Bond (s.sideAt true i) =>
    e.1 ∈ Compact.ball x m ∧ e.tip ∈ Compact.ball x m), χ.f (chord V e / ε)
  have hp := pass_bounds (hs := hs) χ i x m ε V
  change 0 ≤ p ∧ p ≤ 1 at hp
  have hh : ‖S.coeff i x • harmonic l (V x : Amb s.n)‖ ≤ B := by
    rw [← hc (V x)]
    exact hb _
  have he : S.coeff i x • harmonic l (V x : Amb s.n) +
      p • (S.f i x V - S.coeff i x • harmonic l (V x : Amb s.n)) =
      (1-p) • (S.coeff i x • harmonic l (V x : Amb s.n)) + p • S.f i x V := by
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul (p : ℝ), Real.norm_of_nonneg (sub_nonneg.2 hp.2),
    Real.norm_of_nonneg hp.1]
  have h1 := mul_le_mul_of_nonneg_left hh (sub_nonneg.2 hp.2)
  have h2 := mul_le_mul_of_nonneg_left (hb V) hp.1
  linarith

/-- The cutoff reads the patch only. -/
theorem cutoff_local (hx : x ∈ Compact.ball x m)
    (hloc : ∀ V V', Set.EqOn V V' (Compact.ball x m) → S.f i x V = S.f i x V')
    (V V' : Level s true i) (hV : Set.EqOn V V' (Compact.ball x m)) :
    S.cutoff hs χ i x m ε V = S.cutoff hs χ i x m ε V' := by
  unfold SmoothTests.cutoff SmoothTests.remainder
  rw [hV hx, hloc V V' hV]
  congr 2
  refine Finset.prod_congr rfl fun e he => ?_
  rw [Finset.mem_filter] at he
  unfold chord
  rw [hV he.2.1, hV he.2.2]

/-- The cutoff of a measurable test is measurable. -/
theorem measurable_cutoff (hm : Measurable (S.f i x))
    (hc : ∀ e : Sph s.n, S.f i x (fun _ => e) = S.coeff i x • harmonic l (e : Amb s.n)) :
    Measurable (S.cutoff hs χ i x m ε) := by
  let _ := s.levelNeZero hs true i
  have hh : Measurable fun V : Level s true i => S.coeff i x • harmonic l (V x : Amb s.n) := by
    have h : Measurable fun V : Level s true i => S.f i x (fun _ => V x) :=
      hm.comp (Measurable.of_eval fun _ => measurable_pi_apply x)
    have he : (fun V : Level s true i => S.f i x (fun _ => V x)) =
        fun V => S.coeff i x • harmonic l (V x : Amb s.n) := funext fun V => hc (V x)
    exact he ▸ h
  have hp : Measurable fun V : Level s true i => ∏ e ∈
      (Finset.univ.filter fun e : Bond (s.sideAt true i) =>
        e.1 ∈ Compact.ball x m ∧ e.tip ∈ Compact.ball x m), χ.f (chord V e / ε) := by
    refine Finset.measurable_prod _ fun e _ => χ.smooth.continuous.measurable.comp ?_
    have h1 (z : s.LevelSite true i) : Measurable fun V : Level s true i => (V z : Amb s.n) :=
      measurable_subtype_coe.comp (measurable_pi_apply z)
    have h2 : Measurable fun V : Level s true i => chord V e := by
      unfold chord
      exact ((h1 e.1).sub (h1 e.tip)).norm
    exact h2.div_const ε
  have h := hh.add (hp.smul (hm.sub hh))
  exact h

end Cutoff

section Average

variable {s : Schedule} {hs : s.Valid} (i : Fin s.J)

/-- The ancestor one level up is the block of the grid of the step. -/
theorem ancestor_succ (hs : s.Valid) (x : (s.grid hs true i).X) :
    Cal.ancestor s true i.castSucc i.succ x = (s.grid hs true i).index x := by
  have h : (i.succ.val - i.castSucc.val) = 1 := by
    simp
  unfold Cal.ancestor
  rw [h]
  rfl

theorem ancestor_self (hs : s.Valid) (x : (s.grid hs true i).X) :
    Cal.ancestor s true i.castSucc i.castSucc x = x := by
  let _ := s.levelNeZero hs true i.castSucc
  unfold Cal.ancestor
  rw [Nat.sub_self]
  change s.LevelSite true i.castSucc at x
  exact Prod.ext (ZMod.natCast_zmod_val x.1) (ZMod.natCast_zmod_val x.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A descendant of one site has that site as ancestor. -/
theorem ancestor_eq_of_mem (j k : Fin (s.J+1)) (x : s.LevelSite true j)
    (y : s.LevelSite true k) (hx : x ∈ Cal.descendants s hs true j k {y}) :
    Cal.ancestor s true j k x = y := by
  unfold Cal.descendants at hx
  exact Finset.mem_singleton.1 (Finset.mem_filter.1 hx).2

/-- Means over one finite set of close functions are close. -/
theorem norm_mean_sub_le {α : Type*} (P : Finset α) (f g : α → E) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ P, ‖f x - g x‖ ≤ e) :
    ‖(P.card : ℝ)⁻¹ • ∑ x ∈ P, f x - (P.card : ℝ)⁻¹ • ∑ x ∈ P, g x‖ ≤ e := by
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast]
  have hsum : ‖∑ x ∈ P, (f x - g x)‖ ≤ P.card * e :=
    (norm_sum_le_of_le P h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  rcases Nat.eq_zero_or_pos P.card with h0 | h0
  · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
    exact he
  · rw [inv_mul_le_iff₀ (Nat.cast_pos.2 h0)]
    exact hsum

/-- Arithmetic averages over a block of close functions are close. -/
theorem norm_average_sub_le (f g : (s.grid hs true i).X → E)
    (y : (s.grid hs true i).Y) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x, (s.grid hs true i).index x = y → ‖f x - g x‖ ≤ e) :
    ‖Cal.average s hs true i.castSucc i.succ f y -
      Cal.average s hs true i.castSucc i.succ g y‖ ≤ e := by
  refine norm_mean_sub_le _ f g he fun x hx => h x ?_
  exact (ancestor_succ i hs x).symm.trans
    (ancestor_eq_of_mem (s := s) (hs := hs) i.castSucc i.succ x y hx)

/-- Bump averages over a block of close functions are close. -/
theorem norm_bumpAverage_sub_le {φ : ℝ → ℝ} (hφ : IsBump φ)
    (hg : (s.grid hs true i).Legal) (hL : 10 ≤ (s.grid hs true i).L)
    (f g : (s.grid hs true i).X → E) (y : (s.grid hs true i).Y) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x, (s.grid hs true i).index x = y → ‖f x - g x‖ ≤ e) :
    ‖Cal.bumpAverage s hs true φ i.castSucc i.succ f y -
      Cal.bumpAverage s hs true φ i.castSucc i.succ g y‖ ≤ e := by
  let _ := s.levelNeZero hs true i.castSucc
  let _ : NeZero (s.grid hs true i).fine := s.levelNeZero hs true i.castSucc
  change ‖(∑ x : (s.grid hs true i).X, Cal.bumpWeight s hs true φ i.castSucc i.succ y x • f x) -
    ∑ x : (s.grid hs true i).X, Cal.bumpWeight s hs true φ i.castSucc i.succ y x • g x‖ ≤ e
  rw [← Finset.sum_sub_distrib]
  have hfil : (Finset.univ.filter fun k : Fin s.J =>
      i.castSucc.val ≤ k.val ∧ k.val < i.succ.val) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  have hw : ∀ x : (s.grid hs true i).X,
      Cal.bumpWeight s hs true φ i.castSucc i.succ y x =
        if (s.grid hs true i).index x = y then (s.grid hs true i).Q φ y x else 0 := by
    intro x
    have h1 : Cal.ancestor s true i.castSucc i.succ x = (s.grid hs true i).index x :=
      ancestor_succ i hs x
    have h2 : (∏ k ∈ ({i} : Finset (Fin s.J)), (s.grid hs true k).Q φ
        (Cal.ancestor s true i.castSucc k.succ x)
        (Cal.ancestor s true i.castSucc k.castSucc x)) =
        (s.grid hs true i).Q φ ((s.grid hs true i).index x) x := by
      rw [Finset.prod_singleton]
      exact congrArg₂ ((s.grid hs true i).Q φ) h1 (ancestor_self i hs x)
    unfold Cal.bumpWeight
    rw [hfil]
    by_cases hx : (s.grid hs true i).index x = y
    · rw [ite_eq_left hx, ite_eq_left (h1.trans hx)]
      refine h2.trans ?_
      rw [hx]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx (h1.symm.trans h)]
  have hQ0 : ∀ x, 0 ≤ (s.grid hs true i).Q φ y x := fun x =>
    CompactGridFacts.Q_nonneg hφ _ _ _
  have hb : ∀ x : (s.grid hs true i).X,
      ‖Cal.bumpWeight s hs true φ i.castSucc i.succ y x • f x -
        Cal.bumpWeight s hs true φ i.castSucc i.succ y x • g x‖ ≤
      (s.grid hs true i).Q φ y x * e := by
    intro x
    rw [← smul_sub, norm_smul, hw x]
    by_cases hx : (s.grid hs true i).index x = y
    · rw [ite_eq_left hx, Real.norm_of_nonneg (hQ0 x)]
      exact mul_le_mul_of_nonneg_left (h x hx) (hQ0 x)
    · rw [ite_eq_right hx, norm_zero, zero_mul]
      exact mul_nonneg (hQ0 x) he
  refine (norm_sum_le_of_le Finset.univ fun x _ => hb x).trans ?_
  rw [← Finset.sum_mul]
  have h1 : ∑ x : (s.grid hs true i).X, (s.grid hs true i).Q φ y x = 1 :=
    CompactGridFacts.Q_sum hφ hg hL y
  rw [h1, one_mul]

end Average

end SigmaModel.CalCancelLocalisation
