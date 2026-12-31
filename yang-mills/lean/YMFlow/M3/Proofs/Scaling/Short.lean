module

public import YMFlow.M3.Proofs.Scaling.Fine
public import YMFlow.M3.Proofs.Scaling.Cont
import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart05
import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Torus.Torus05

/-!
# x.scaling, helper: the short range bound of the class `O_a`

A family of kernels commuting with the magnetic translations and with `ad_X` has coefficients in transport frames
invariant under the shifts; if every pair at distance `≤ 1` is the shift of a pair of a finite set and the coefficients
at a fixed pair are affine in `log R`, they are at most `K(1 + log R)` at distance `≤ 1`. The pairs of fine links, and
of fine points and fine links, at coarse distance `≤ 1` are shifts of pairs whose base points lie in fixed boxes.
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

variable {N : ℕ}

theorem short_bound_generic {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} (hp : Lib.Torus.ShiftPos dS)
    (hp' : Lib.Torus.ShiftPos dS') {F : ℝ → TKer N S S'}
    (hcomm : ∀ R : ℝ, 2 ≤ R → (F R).CommMagnetic X dS dS' ∧ (F R).CommColourX X)
    (P : Set (S × S')) (hP : P.Finite)
    (hrep : ∀ s s', enorm4 (dS.pos s - dS'.pos s') ≤ 1 → ∃ u : Pt ℤ, (dS.shift u s, dS'.shift u s') ∈ P)
    (haff : ∀ (j : Fin 3) s s' α β, Lib.SUChart.AffLog (fun R => taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β))) :
    ∃ K : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β, enorm4 (dS.pos s - dS'.pos s') ≤ 1 →
      |taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β)| ≤ K * (1 + Real.log R) := by
  obtain ⟨K, hK⟩ := Lib.Misc.uniform_of_finite hP (P := fun p K => ∀ (j : Fin 3) (α β : LieIdx N), ∀ R : ℝ, 2 ≤ R →
      |taylorCoeff j (fun t => (F R).frame X dS dS' t p.1 p.2 α β)| ≤ K * (1 + Real.log R))
    (fun p K K' hKK' h j α β => Lib.Misc.logBound_mono hKK' (h j α β))
    (fun p _ => Lib.Misc.uniform_of_fintype (ι := Fin 3 × LieIdx N × LieIdx N)
      (P := fun i K => ∀ R : ℝ, 2 ≤ R →
        |taylorCoeff i.1 (fun t => (F R).frame X dS dS' t p.1 p.2 i.2.1 i.2.2 )| ≤ K * (1 + Real.log R))
      (fun i K K' hKK' h => Lib.Misc.logBound_mono hKK' h)
      (fun i => (haff i.1 p.1 p.2 i.2.1 i.2.2).bound) |>.imp fun K h j α β => h (j, α, β))
  refine ⟨K, fun R hR j s s' α β hs => ?_⟩
  obtain ⟨u, hu⟩ := hrep s s' hs
  have hj : (j : ℕ) ≤ 2 := by omega
  have h := congrArg (fun M : LieEnd N => M α β)
    (Lib.Torus.tcM_frame_shift hp hp' (hcomm R hR).1 (hcomm R hR).2 u s s' hj)
  simp only [Lib.Taylor.tcM_Scaling] at h
  rw [← h]
  exact hK _ hu j α β R hR

/-- The box of base points. -/
def boxL (b : ℕ) : Set (Pt ℤ) := Set.Icc (0 : Pt ℤ) (fun _ => (b : ℤ))

/-- The box of the second base points. -/
def boxR (b : ℕ) : Set (Pt ℤ) := Set.Icc (fun _ => -((b : ℤ) + 1)) (fun _ => (b : ℤ) + ((b : ℤ) + 1))

/-- The pairs of fine links with base points in the boxes. -/
def repLL (b : ℕ) : Set (Link ℤ × Link ℤ) := {pr | pr.1.1 ∈ boxL b ∧ pr.2.1 ∈ boxR b}

/-- The pairs of a fine point and a fine link with base points in the boxes. -/
def repPL (b : ℕ) : Set (Pt ℤ × Link ℤ) := {pr | pr.1 ∈ boxL b ∧ pr.2.1 ∈ boxR b}

theorem repLL_finite (b : ℕ) : (repLL b).Finite := finite_box _ _ _ _

theorem repPL_finite (b : ℕ) : (repPL b).Finite := by
  have h : repPL b = boxL b ×ˢ (boxR b ×ˢ Set.univ) := by
    ext pr
    simp [repPL]
  rw [h]
  exact (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod Set.finite_univ)

theorem fine_diff' (b : ℕ) (hb : 1 ≤ b) (u v : Dir → ℝ) :
    u - v = (b : ℝ) • ((b : ℝ)⁻¹ • u - (b : ℝ)⁻¹ • v) := by
  rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (Lib.Resolvent.bne0 hb), one_smul, one_smul]

theorem coord_of_fine {b : ℕ} (hb : 1 ≤ b) {p p' : Pt ℤ} {v v' : Dir → ℝ} (hv : ∀ i, |v i| ≤ 1 / 2)
    (hv' : ∀ i, |v' i| ≤ 1 / 2)
    (hd : enorm4 ((b : ℝ)⁻¹ • (ptR p + v) - (b : ℝ)⁻¹ • (ptR p' + v')) ≤ 1) (i : Dir) :
    |p' i - p i| ≤ (b : ℤ) + 1 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hD : enorm4 ((ptR p + v) - (ptR p' + v')) ≤ b := by
    rw [fine_diff' b hb, Lib.Misc.enorm4_smul (by linarith)]
    nlinarith [Lib.Misc.enorm4_nonneg ((b : ℝ)⁻¹ • (ptR p + v) - (b : ℝ)⁻¹ • (ptR p' + v'))]
  have := int_coord_bound hv hv' hD i
  exact_mod_cast this

theorem rep_LL {b : ℕ} (hb : 1 ≤ b) (e e' : Link ℤ)
    (hd : enorm4 ((fineLinkSites b).pos e - (fineLinkSites b).pos e') ≤ 1) :
    ∃ u : Pt ℤ, ((fineLinkSites b).shift u e, (fineLinkSites b).shift u e') ∈ repLL b := by
  have hc := coord_of_fine hb (abs_half_single e.2) (abs_half_single e'.2) hd
  obtain ⟨u, h1, h2⟩ := exists_shift_box hb e.1 e'.1 ((b : ℤ) + 1) hc
  exact ⟨u, h1, h2⟩

theorem rep_PL {b : ℕ} (hb : 1 ≤ b) (x : Pt ℤ) (e' : Link ℤ)
    (hd : enorm4 ((finePtSites b).pos x - (fineLinkSites b).pos e') ≤ 1) :
    ∃ u : Pt ℤ, ((finePtSites b).shift u x, (fineLinkSites b).shift u e') ∈ repPL b := by
  have h0 : ∀ i, |(0 : Dir → ℝ) i| ≤ 1 / 2 := fun i => by simp
  have hd' : enorm4 ((b : ℝ)⁻¹ • (ptR x + 0) - (b : ℝ)⁻¹ • (ptR e'.1 + (1 / 2 : ℝ) • Pi.single e'.2 1)) ≤ 1 := by
    rw [add_zero]
    exact hd
  have hc := coord_of_fine hb h0 (abs_half_single e'.2) hd'
  obtain ⟨u, h1, h2⟩ := exists_shift_box hb x e'.1 ((b : ℤ) + 1) hc
  exact ⟨u, h1, h2⟩

end YMFlow.M3.Proofs.Scaling
