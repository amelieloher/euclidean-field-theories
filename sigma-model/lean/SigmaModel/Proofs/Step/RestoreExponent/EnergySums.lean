module

public import SigmaModel.Proofs.Step.RestoreExponent.Sums
public import SigmaModel.Proofs.Step.FoldSums.EnergyRows
public import SigmaModel.Proofs.Step.FoldSums.Grouping
public import SigmaModel.Proofs.Count.TransferCover.KineticDifference
public import SigmaModel.Proofs.Step.ChangeBounds.Graph

/-! Regrouping the kinetic terms and the mask changes, RestoreExponent (L2068–L2080). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical ChangeBoundsProof

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

abbrev Edge := EdgeOf Lattice
abbrev Triple := Edge × Edge × Edge

/-- Absolute row bounds for the energy kernel used in the restoration identity. -/
structure EnergyRows where
  B : ℝ
  nonneg : 0 ≤ B
  rows : ∀ e : Edge, Summable fun f : Edge =>
    ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖
  bound : ∀ e : Edge, (∑' f : Edge,
    ‖R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ B

@[expose] noncomputable def chordPart (Y : Lattice) (l : Triple) (V : Config Lattice n) : ℝ :=
  if l.2.1 = l.1 ∧ l.2.2 = l.1 then
    coarseEndWeight Periods.plane l.1 Y / 2 * R.geom.c₀ *
      ‖Periods.plane.diff V l.1‖ ^ 2 else 0

theorem chordPart_off_star (Y : Lattice) (l : Triple) (V : Config Lattice n)
    (h : l.1 ∉ R.star Y) : chordPart R Y l V = 0 := by
  have h₁ : l.1.1 ≠ Y := fun hh => h ((star_mem R Y l.1).mpr (Or.inl hh))
  have h₂ : Periods.plane.tip l.1 ≠ Y := fun hh => h ((star_mem R Y l.1).mpr (Or.inr hh))
  simp [chordPart, coarseEndWeight, h₁, h₂]

theorem chordPart_abs (Y : Lattice) (V : Config Lattice n) :
    Summable fun l => ‖chordPart R Y l V‖ := by
  apply summable_of_ne_finset_zero (s := (R.star Y).image fun e => (e,e,e))
  intro l hl
  by_cases h : l.1 ∈ R.star Y
  · have hn : ¬ (l.2.1 = l.1 ∧ l.2.2 = l.1) := by
      intro h'
      apply hl
      exact Finset.mem_image.mpr ⟨l.1, h, by rcases l with ⟨e,f,g⟩; simp_all⟩
    simp [chordPart, hn]
  · simp [chordPart_off_star R Y l V h]

theorem rootPart_abs (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n) :
    Summable fun l : Triple => ‖R.rootPart Y l.1 l.2.1 l.2.2 V‖ := by
  let K (e f : Edge) := R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2
  apply (FoldSums.root_majorant K Y hR.B hR.nonneg hR.rows hR.bound).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro l
  let S : Restoration 𝕜 n := { R with geom := { R.geom with edge := fun _ _ _ _ => 0 } }
  simpa [S, Restoration.rootPart, Real.norm_eq_abs, K, abs_mul, abs_div] using
    R.rootPart_sub_le S Y l.1 l.2.1 l.2.2 V

theorem squareAvg_abs (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n) :
    Summable fun l : Triple => ‖R.squareAvg Y l.1 l.2.1 l.2.2 V‖ := by
  unfold Restoration.squareAvg
  have h := summable_norm_finset_family R.sym
    (fun γ (l : Triple) => R.squarePart Y l.1 l.2.1 l.2.2 (Restoration.turned γ Y V))
    (fun γ _ => summable_norm_add_family
      (chordPart_abs R Y (Restoration.turned γ Y V))
      (rootPart_abs R hR Y (Restoration.turned γ Y V)))
  simpa only [norm_div] using h.div_const ‖(R.sym.card : ℝ)‖

private noncomputable def energyKey (Y : Lattice) (l : Triple) :
    Finset Lattice × Finset Edge :=
  (Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2), R.squareGraph Y l.2.1 l.2.2)

private theorem energyRaw_group (Y : Lattice) (V : Config Lattice n)
    (p : Finset Lattice × Finset Edge) :
    R.energyRaw Y p.1 p.2 V =
      ((∑' l : {l : Triple // energyKey R Y l = p},
        R.squareAvg Y l.1.1 l.1.2.1 l.1.2.2 V : ℝ) : 𝕜) := by
  unfold Restoration.energyRaw
  congr 1
  rw [← tsum_indicator_fiber (energyKey R Y)
    (fun l : Triple => R.squareAvg Y l.1 l.2.1 l.2.2 V) p]
  apply tsum_congr
  intro l
  by_cases he : R.squareGraph Y l.2.1 l.2.2 = p.2 <;> simp [energyKey, he, Prod.ext_iff]

theorem energyRaw_masked_sum (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n) :
    (∑' p : Finset Lattice × Finset Edge,
      Periods.plane.short R.u p.2 V * R.energyRaw Y p.1 p.2 V) =
      ((∑' l : Triple, Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V *
        R.squareAvg Y l.1 l.2.1 l.2.2 V : ℝ) : 𝕜) := by
  let m := fun p : Finset Lattice × Finset Edge => Periods.plane.short (𝕜 := ℝ) R.u p.2 V
  have hm (p : Finset Lattice × Finset Edge) : ‖m p‖ ≤ 1 := by
    unfold m Periods.short
    split <;> simp
  change _ = ((∑' l : Triple, m (energyKey R Y l) *
    R.squareAvg Y l.1 l.2.1 l.2.2 V : ℝ) : 𝕜)
  rw [← tsum_grouped_mul (energyKey R Y)
    (fun l => R.squareAvg Y l.1 l.2.1 l.2.2 V) m (squareAvg_abs R hR Y V) 1 hm,
    RCLike.ofReal_tsum]
  apply tsum_congr
  intro p
  rw [energyRaw_group, RCLike.ofReal_mul]
  by_cases h : Periods.plane.Short R.u p.2 V <;> simp [m, Periods.short, h]

theorem rootChange_abs (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n) :
    Summable fun l => ‖R.maskedRootContribution Y l V‖ := by
  let K (e f : Edge) := R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2
  apply (FoldSums.root_majorant K Y hR.B hR.nonneg hR.rows hR.bound).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro l
  simpa [K, Real.norm_eq_abs, abs_mul] using R.maskedRootContribution_abs_le Y l V

theorem energyChange_sum (hR : EnergyRows R) (Y : Lattice) (V : Config Lattice n) :
    (∑' P, R.energyChange Y P V) =
      ((∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
        (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
          Periods.plane.short R.u (R.star Y) V * (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2)) +
        ∑' l, R.maskedRootContribution Y l V : ℝ) : 𝕜) := by
  let key (l : Triple) :=
    Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2)
  let f := fun l => R.maskedRootContribution Y l V
  let c := ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
    (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
      Periods.plane.short R.u (R.star Y) V * (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2))
  let d (P : Finset Lattice) := if P = Periods.plane.ball R.M Y then c else 0
  have hd : Summable d := by
    apply summable_of_ne_finset_zero (s := {Periods.plane.ball R.M Y})
    intro P hP
    simp [d, Finset.notMem_singleton.mp hP]
  obtain ⟨hf, hsum⟩ := summable_grouped_fibers key f (rootChange_abs R hR Y V)
  have heq (P : Finset Lattice) :
      R.energyChange Y P V = ((d P + ∑' l : {l // key l = P}, f l.1 : ℝ) : 𝕜) := by
    rw [← tsum_indicator_fiber key f P]
    simp only [Restoration.energyChange, d, c, f, key, Restoration.maskedRootContribution]
    congr 1
    congr 1
    apply tsum_congr
    intro l
    by_cases h : Periods.plane.ball R.M Y ∪
      Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P <;> simp [h]
  simp only [heq, ← RCLike.ofReal_tsum]
  congr 1
  rw [hd.tsum_add hf.of_norm, hsum, tsum_eq_single (Periods.plane.ball R.M Y)]
  · simp [d, c, f]
  · intro P hP
    simp [d, hP]

end SigmaModel.RestoreExponentProof

