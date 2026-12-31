module

public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Lp
public import SigmaModel.Proofs.Tilt.ProjectedCoupling.Blocks
public import SigmaModel.Defs.Compact.Tests
import SigmaModel.Proofs.Tilt.ProjectedCoupling.Pointwise
import SigmaModel.Proofs.Geom.ShortRotation.SpinChordProjection
import SigmaModel.Proofs.Tools.SphereBasics.Geometry

/-!
# The telescoping estimate of the projected error

Support for `TiltProjectedCoupling`, Step 2 of the proof (P2:L5634–5659), for random fields on an
abstract probability space. The hypotheses are the atoms of the paper: parent-child chords,
the initial error and its bump average, the noise chords, the failure indicators, and the
rotation of the noise.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

noncomputable section

variable {s : Schedule} {hs : s.Valid} {Z : Type*} [MeasurableSpace Z]

/-- Two coupled runs: the fields at all levels, the observations, the failure events and the
anchor, as random variables on `Z`. -/
structure Sample (hs : s.Valid) (Z : Type*) where
  /-- The bump of the block averages. -/
  φ : ℝ → ℝ
  /-- The fields of the first run. -/
  V : (m : Fin (s.J+1)) → Z → Config (s.LevelSite true m) s.n
  /-- The fields of the second run. -/
  V' : (m : Fin (s.J+1)) → Z → Config (s.LevelSite true m) s.n
  /-- The observations of the first run. -/
  W : (l : Fin s.J) → Z → (s.grid hs true l).Y → Amb s.n
  /-- The observations of the second run. -/
  W' : (l : Fin s.J) → Z → (s.grid hs true l).Y → Amb s.n
  /-- The sites where the output may differ from the observation. -/
  Bad : (l : Fin s.J) → Z → (s.grid hs true l).Y → Prop
  /-- The terminal site below which the sites are addressed. -/
  anchor : Z → s.LevelSite true (Fin.last s.J)

/-- The site of level `m` with offset `a` from the anchor. -/
@[expose] def Sample.site (X : Sample hs Z) (m : Fin (s.J+1)) (z : Z) (a : Site 0 0) :
    s.LevelSite true m :=
  placed s.L (s.J - m.val) (X.anchor z) a

omit [MeasurableSpace Z] in
theorem Sample.child_site (X : Sample hs Z) (l : Fin s.J) (z : Z) (b : Site 0 0)
    (e : Fin s.L × Fin s.L) :
    child (hs := hs) l (X.site l.succ z b : (s.grid hs true l).Y) e =
      (X.site l.castSucc z (childOffset b e) : (s.grid hs true l).X) := by
  have h1 : s.J - l.castSucc.val = (s.J - l.succ.val) + 1 := by
    have := l.isLt
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  unfold Sample.site
  rw [h1]
  exact child_placed l _ b e _

/-- The atoms of Step 1 and Step 2: every chord is of size `g = spinNoise b` in the norms below,
for the sites below the target offset `a₀` of level `t`. -/
structure Atoms (X : Sample hs Z) (μ : Measure Z) (i t : Fin (s.J+1)) (a₀ : Site 0 0)
    (p K g Cr : ℝ) : Prop where
  level : i ≤ t
  bump : IsBump X.φ
  legal : ∀ l : Fin s.J, (s.grid hs true l).Legal
  side : 10 ≤ s.L
  measV : ∀ m a, Measurable fun z => (X.V m z (X.site m z a) : Amb s.n)
  measV' : ∀ m a, Measurable fun z => (X.V' m z (X.site m z a) : Amb s.n)
  measW : ∀ (l : Fin s.J) a, Measurable fun z => X.W l z (X.site l.succ z a)
  measW' : ∀ (l : Fin s.J) a, Measurable fun z => X.W' l z (X.site l.succ z a)
  chord : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t →
    ∀ b ∈ desc s.L a₀ (t.val - l.succ.val), ∀ e : Fin s.L × Fin s.L,
    Lpb μ (4*p) (fun z => ‖(X.V l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
      (X.V l.succ z (X.site l.succ z b) : Amb s.n)‖) (K*g)
  chord' : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t →
    ∀ b ∈ desc s.L a₀ (t.val - l.succ.val), ∀ e : Fin s.L × Fin s.L,
    Lpb μ (4*p) (fun z => ‖(X.V' l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
      (X.V' l.succ z (X.site l.succ z b) : Amb s.n)‖) (K*g)
  initial : ∀ a ∈ desc s.L a₀ (t.val - i.val),
    Lpb μ (4*p) (fun z => ‖(X.V i z (X.site i z a) : Amb s.n) -
      (X.V' i z (X.site i z a) : Amb s.n)‖) (K*g)
  average : Lpb μ p (fun z => ‖Cal.bumpAverage s hs true X.φ i t
    (fun y => (X.V i z y : Amb s.n) - (X.V' i z y : Amb s.n)) (X.site t z a₀)‖) (K*g^4)
  noise : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t →
    ∀ b ∈ desc s.L a₀ (t.val - l.succ.val),
    Lpb μ (3*p) (fun z => ‖X.W l z (X.site l.succ z b) -
      hat ((s.grid hs true l).mean X.φ (X.V l.castSucc z) (X.site l.succ z b))‖) (K*g)
  noise' : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t →
    ∀ b ∈ desc s.L a₀ (t.val - l.succ.val),
    Lpb μ (3*p) (fun z => ‖X.W' l z (X.site l.succ z b) -
      hat ((s.grid hs true l).mean X.φ (X.V' l.castSucc z) (X.site l.succ z b))‖) (K*g)
  bad : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t →
    ∀ b ∈ desc s.L a₀ (t.val - l.succ.val),
    Lpb μ p ({z | X.Bad l z (X.site l.succ z b)}.indicator fun _ => 1) (K*g^3)
  good : ∀ᵐ z ∂μ, ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t → ∀ y, ¬ X.Bad l z y →
    (X.V l.succ z y : Amb s.n) = X.W l z y ∧ (X.V' l.succ z y : Amb s.n) = X.W' l z y
  mean0 : ∀ᵐ z ∂μ, ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t → ∀ y,
    (s.grid hs true l).mean X.φ (X.V l.castSucc z) y ≠ 0 ∧
      (s.grid hs true l).mean X.φ (X.V' l.castSucc z) y ≠ 0
  rot : ∀ᵐ z ∂μ, ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t → ∀ y,
    let m := (s.grid hs true l).mean X.φ (X.V l.castSucc z) y
    let m' := (s.grid hs true l).mean X.φ (X.V' l.castSucc z) y
    ‖Bg.spinProj (hat m) ((X.W' l z y - hat m') - (X.W l z y - hat m))‖ ≤
        Cr * ‖hat m - hat m'‖ * ‖X.W l z y - hat m‖ *
          (‖X.W l z y - hat m‖ + ‖hat m - hat m'‖) ∧
      ‖(X.W' l z y - hat m') - (X.W l z y - hat m)‖ ≤
        ‖hat m - hat m'‖ * ‖X.W l z y - hat m‖

omit [MeasurableSpace Z] in
/-- The block mean as an average over the positions of the children. -/
theorem Sample.mean_eq (X : Sample hs Z) (l : Fin s.J)
    (U : Config (s.LevelSite true l.castSucc) s.n) (z : Z) (b : Site 0 0) :
    (s.grid hs true l).mean X.φ U (X.site l.succ z b) =
      ∑ e, weight s X.φ e • (U (X.site l.castSucc z (childOffset b e)) : Amb s.n) := by
  refine (sum_Q_smul (hs := hs) X.φ l (X.site l.succ z b)
    (fun x => (U x : Amb s.n))).trans ?_
  exact Finset.sum_congr rfl fun e _ => by rw [X.child_site]

section chain

variable {X : Sample hs Z} {μ : Measure Z} {i t : Fin (s.J+1)} {a₀ : Site 0 0} {M : ℝ}

/-- A chain of parent-child chords bounds the chord to the ancestor at level `t`. -/
theorem Sample.chain (U : (m : Fin (s.J+1)) → Z → Config (s.LevelSite true m) s.n)
    {r : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (hU : ∀ m a, Measurable fun z => (U m z (X.site m z a) : Amb s.n))
    (hc : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ t →
      ∀ b ∈ desc s.L a₀ (t.val - l.succ.val), ∀ e : Fin s.L × Fin s.L,
      Lpb μ r (fun z => ‖(U l.castSucc z (X.site l.castSucc z (childOffset b e)) : Amb s.n) -
        (U l.succ z (X.site l.succ z b) : Amb s.n)‖) M)
    (d : ℕ) : ∀ m : Fin (s.J+1), m.val + d = t.val → i ≤ m → ∀ a ∈ desc s.L a₀ d,
    Lpb μ r (fun z => ‖(U m z (X.site m z a) : Amb s.n) -
      (U t z (X.site t z a₀) : Amb s.n)‖) (d * M) := by
  induction d with
  | zero =>
    intro m hm _ a ha
    obtain rfl : m = t := Fin.ext (by omega)
    obtain rfl : a = a₀ := Finset.mem_singleton.mp ha
    simp only [sub_self, norm_zero, Nat.cast_zero, zero_mul]
    exact Lpb.zero
  | succ d ih =>
    intro m hm him a ha
    have htJ : t.val < s.J + 1 := t.isLt
    obtain ⟨l, rfl⟩ : ∃ l : Fin s.J, l.castSucc = m := ⟨⟨m.val, by omega⟩, rfl⟩
    have hm' : l.succ.val + d = t.val := by
      simp only [Fin.val_succ, Fin.val_castSucc] at hm ⊢
      omega
    have hlt : l.succ ≤ t := Fin.le_def.mpr (by omega)
    have hil : i ≤ l.succ := him.trans (Fin.castSucc_lt_succ).le
    obtain ⟨b, hb, e, rfl⟩ := mem_desc_succ ha
    have hb' : b ∈ desc s.L a₀ (t.val - l.succ.val) := by
      rwa [show t.val - l.succ.val = d by omega]
    have h1 := hc l him hlt b hb' e
    have h2 := ih l.succ hm' hil b hb
    refine ((h1.add hr h2 hM (by positivity)).mono ((hU _ _).sub (hU _ _)).norm
      (fun _ => norm_nonneg _) (ae_of_all _ fun z => ?_)).weaken (le_of_eq (by push_cast; ring))
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end chain

end

end SigmaModel.TiltProjectedCoupling
