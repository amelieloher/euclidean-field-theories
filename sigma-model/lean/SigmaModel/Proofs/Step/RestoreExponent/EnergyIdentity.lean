module

public import SigmaModel.Proofs.Step.RestoreExponent.EnergySymmetry
public import SigmaModel.Proofs.Step.RestoreExponent.EnergyStar

/-! Cancellation of the kinetic masks at one anchor (RestoreExponent, L2068–L2080). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical ChangeBoundsProof

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem short_abs (Y : Lattice) (V : Config Lattice n) (l : Triple) :
    ‖Periods.plane.short (𝕜 := ℝ) R.u (R.squareGraph Y l.2.1 l.2.2) V‖ ≤ 1 := by
  unfold Periods.short
  split <;> simp

private theorem mask_abs (V : Config Lattice n) (e : Edge) :
    ‖Periods.plane.mask R.geom.rStar R.u V e‖ ≤ 1 := by
  unfold Periods.mask
  split <;> simp

theorem rootAnchor_abs (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n) :
    Summable fun l : Triple => ‖Periods.plane.mask R.geom.rStar R.u V l.1 *
      R.rootPart Y l.1 l.2.1 l.2.2 V‖ := by
  apply (rootPart_abs R hR Y V).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro l
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_abs R V l.1)

private theorem chordPart_sum (Y : Lattice) (V : Config Lattice n) :
    (∑' l, chordPart R Y l V) = chordAnchor R Y V := by
  rw [(chordPart_abs R Y V).of_norm.tsum_prod]
  unfold chordAnchor
  apply tsum_congr
  intro e
  rw [tsum_eq_single (e,e)]
  · simp [chordPart]
  · intro l hl
    have hn : ¬ (l.1 = e ∧ l.2 = e) := fun h => hl (Prod.ext h.1 h.2)
    simp [chordPart, hn]

private theorem chordPart_mask (Y : Lattice) (V W : Config Lattice n) (l : Triple) :
    Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V * chordPart R Y l W =
      Periods.plane.short R.u (R.star Y) V * chordPart R Y l W := by
  by_cases h : l.1 ∈ R.star Y
  · by_cases h' : l.2.1 = l.1 ∧ l.2.2 = l.1
    · rw [h'.1, h'.2, squareGraph_star R Y l.1 h]
    · simp [chordPart, h']
  · simp [chordPart_off_star R Y l W h]

private theorem chordAnchor_star (Y : Lattice) (V : Config Lattice n) :
    chordAnchor R Y V = ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
      (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2) := by
  unfold chordAnchor
  rw [tsum_eq_sum (s := R.star Y)]
  · apply Finset.sum_congr rfl
    intro e _
    ring
  · intro e he
    have h : ¬ (e.1 = Y ∨ Periods.plane.tip e = Y) :=
      fun h => he ((star_mem R Y e).mpr h)
    push Not at h
    simp [coarseEndWeight, h.1, h.2]

private theorem root_chord_avg_sum (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) {ε : EdgeCoef}
    (hgeom : ∀ e f : Edge, R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 =
      edgeKer ε e f) (hQ : ε.IsTurnInvariant) (hS : R.sym = Finset.univ → ε.swap = ε) :
    (∑' l : Triple, Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V *
      R.squareAvg Y l.1 l.2.1 l.2.2 V) +
      (∑' l, R.maskedRootContribution Y l V) =
      Periods.plane.short R.u (R.star Y) V * chordAnchor R Y V + rootAnchor R Y V := by
  let m (l : Triple) := Periods.plane.short (𝕜 := ℝ) R.u (R.squareGraph Y l.2.1 l.2.2) V
  let W := fun γ => Restoration.turned γ Y V
  let d := fun γ (l : Triple) => Periods.plane.short (𝕜 := ℝ) R.u (R.star Y) V *
    chordPart R Y l (W γ)
  let a := fun γ (l : Triple) => Periods.plane.mask R.geom.rStar R.u (W γ) l.1 *
    R.rootPart Y l.1 l.2.1 l.2.2 (W γ)
  have hms : Summable fun l : Triple => m l * R.squareAvg Y l.1 l.2.1 l.2.2 V := by
    apply (squareAvg_abs R hR Y V).of_norm_bounded
    intro l
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (short_abs R Y V l)
  rw [← hms.tsum_add (rootChange_abs R hR Y V).of_norm]
  have hpoint (l : Triple) :
      m l * R.squareAvg Y l.1 l.2.1 l.2.2 V + R.maskedRootContribution Y l V =
        (∑ γ ∈ R.sym, (d γ l + a γ l)) / R.sym.card := by
    unfold Restoration.squareAvg Restoration.maskedRootContribution
    change m l * ((∑ γ ∈ R.sym, R.squarePart Y l.1 l.2.1 l.2.2 (W γ)) / R.sym.card) +
      (∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (W γ) l.1 -
        m l) * R.rootPart Y l.1 l.2.1 l.2.2 (W γ)) / R.sym.card = _
    rw [← mul_div_assoc, Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro γ _
    change m l * (chordPart R Y l (W γ) + R.rootPart Y l.1 l.2.1 l.2.2 (W γ)) +
      (Periods.plane.mask R.geom.rStar R.u (W γ) l.1 - m l) *
        R.rootPart Y l.1 l.2.1 l.2.2 (W γ) = d γ l + a γ l
    calc
      _ = m l * chordPart R Y l (W γ) +
          Periods.plane.mask R.geom.rStar R.u (W γ) l.1 *
            R.rootPart Y l.1 l.2.1 l.2.2 (W γ) := by ring
      _ = _ := by
        rw [show m l * chordPart R Y l (W γ) = d γ l from
          chordPart_mask R Y V (W γ) l]
  simp only [hpoint, tsum_div_const]
  have hd (γ : Bool × Bool × Bool) : Summable (d γ) :=
    (chordPart_abs R Y (W γ)).of_norm.mul_left _
  have ha (γ : Bool × Bool × Bool) : Summable (a γ) :=
    (rootAnchor_abs R hR Y (W γ)).of_norm
  rw [Summable.tsum_finsetSum (fun γ _ => (hd γ).add (ha γ))]
  have hsum (γ : Bool × Bool × Bool) (hγ : γ ∈ R.sym) :
      (∑' l, (d γ l + a γ l)) = Periods.plane.short R.u (R.star Y) V *
        chordAnchor R Y V + rootAnchor R Y V := by
    rw [(hd γ).tsum_add (ha γ)]
    change (_ + rootAnchor R Y (W γ)) = _
    simp only [d, tsum_mul_left, chordPart_sum, W, chordAnchor_turned R hs Y γ hγ,
      rootAnchor_turned R hgeom hQ hS hs Y γ hγ]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard := FormalContraction.sym_card_pos (hs.elim Or.inr Or.inl)
  exact mul_div_cancel_left₀ _ hcard.ne'

theorem energy_anchor_sum (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n)
    (hs : R.sym = Finset.univ ∨ R.sym = turnCodes) {ε : EdgeCoef}
    (hgeom : ∀ e f : Edge, R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 =
      edgeKer ε e f) (hQ : ε.IsTurnInvariant) (hS : R.sym = Finset.univ → ε.swap = ε) :
    (∑' p : Finset Lattice × Finset Edge,
      Periods.plane.short R.u p.2 V * R.energyRaw Y p.1 p.2 V) +
      (∑' P, R.energyChange Y P V) =
      ((∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
        surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖) +
        rootAnchor R Y V : ℝ) := by
  rw [energyRaw_masked_sum R hR Y V, energyChange_sum R hR Y V, ← RCLike.ofReal_add]
  congr 1
  rw [add_comm (∑ e ∈ R.star Y, _) (∑' l, R.maskedRootContribution Y l V),
    ← add_assoc, root_chord_avg_sum R hR Y V hs hgeom hQ hS, chordAnchor_star]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mul_left_comm _ (Periods.plane.short (𝕜 := ℝ) R.u (R.star Y) V)]
  ring

end SigmaModel.RestoreExponentProof
