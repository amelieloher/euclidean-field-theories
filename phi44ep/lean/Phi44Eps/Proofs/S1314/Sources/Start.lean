module

public import Phi44Eps.Statements.S9.LinearEquation
public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.S1314.MassDerivative.Start
import Phi44Eps.Proofs.S1314.Sources.Euler
import Phi44Eps.Proofs.S1314.Sources.Laws
import Phi44Eps.Proofs.S1314.Sources.Mass
import Phi44Eps.Proofs.S1314.Sources.MassRep
import Phi44Eps.Proofs.S1314.Sources.Norms
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Replica.FreeWords

/-!
# The derivative in the mass at the first length

Paper `paper/phi44eps.tex`, lines 5381 and 5404. All weak laws at the length `R_*` have cumulants with common bounds of every power, and `-∂_λ log Z_{R_*}` is `massA · E_h[½⟨φ,Pφ⟩] + massB · E_h[⟨h,φ⟩]` with a common majorant of `P`. For the Ising
model `massA = b⁻¹` and `massB = (2b)⁻¹`, and `b = E[φ(0)²] ≥ c` at the length `R_*`. The bounds of the linear equation (`LinearEquation.partLoss.Stmt`) are not used.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace SourceFlow

open Transfer

variable {ε : ℝ} {lam R : ℝ}

private theorem twoPoint_zero_ising (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hl : lam < 0) (hR : 0 < R) : twoPoint (cutLaw ε ⊤ lam R 0) 0 = -lam := by
  have hgb : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hl⟩
  have hP : IsProbabilityMeasure (cutLaw ε ⊤ lam R 0) := (ReplicaWords.hasExpMoments_free hgb (FlowSeries.isInteractionKernel_cutKernel hε lam hR)).1
  have hae := ((secondMomentBound ε hε ⊤ lam (ENNReal.ofReal R) hgb (ENNReal.ofReal_pos.2 hR)).1 rfl).2
  rw [cutLawTop_ofReal ε ⊤ lam hR] at hae
  calc twoPoint (cutLaw ε ⊤ lam R 0) 0 = ∫ _, -lam ∂cutLaw ε ⊤ lam R 0 := integral_congr_ae (hae.mono fun φ hφ => (pow_two (φ 0)).symm.trans (hφ 0))
    _ = -lam := by simp

/-- The weak laws at the lengths in `[1,b]` with `-λ ≥ c` for the Ising model. -/
private def startLaws (C : ℝ) (Cl cl : ℕ → ℝ) (b c : ℝ) : Set LawIndex := {i | i ∈ boundedLaws C Cl cl b ∧ (i.g = ⊤ → c ≤ -i.lam)}

section

variable {C b c : ℝ} {Cl cl : ℕ → ℝ} (hcl : ∀ l, 0 < cl l) (hc : 0 < c)
include hcl

private theorem laws : LawFam (startLaws C Cl cl b c) LawIndex.law := (lawFam_weak hcl C Cl b).subset fun _ hi => hi.1

omit hcl in
private theorem kernels : FastFam (startLaws C Cl cl b c) fun i => massKernel i.ε i.g i.R := fastFam_massKernel b (fun _ hi => hi.1.1) fun _ hi => hi.1.2.2

omit hcl in
private theorem rep {i : LawIndex} (hi : i ∈ startLaws C Cl cl b c) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ j, (q j).support.Finite) :
    massJet i.ε i.g i.lam i.R l h q = massA i.g i.lam * pairJet (massKernel i.ε i.g i.R) i.law l h q + massB i.g i.lam * eulerJet (logJet i.law) l h q :=
  massJet_eq hi.1.1 hi.1.2.1.param hi.1.2.2.1 (hi.1.2.1.chi i.R rfl) hh hl hq

include hc in
omit hcl in
private theorem factors {i : LawIndex} (hi : i ∈ startLaws C Cl cl b c) : |massA i.g i.lam| ≤ max 1 c⁻¹ ∧ |massB i.g i.lam| ≤ max 1 c⁻¹ := by
  have h1 : 0 < c⁻¹ := inv_pos.2 hc
  by_cases hg : i.g = ⊤
  · have h2 := hi.2 hg
    have h3 := hc.trans_le h2
    have h4 := inv_anti₀ hc h2
    have h5 : (2 * -i.lam)⁻¹ ≤ (-i.lam)⁻¹ := inv_anti₀ h3 (by linarith)
    simp only [massA, massB, hg, ite_true]
    rw [abs_of_pos (inv_pos.2 h3), abs_of_pos (inv_pos.2 (by linarith : 0 < 2 * -i.lam))]
    exact ⟨h4.trans (le_max_right _ _), (h5.trans h4).trans (le_max_right _ _)⟩
  · simp only [massA, massB, hg, ite_false, abs_one, abs_zero]
    exact ⟨le_max_left _ _, zero_le_one.trans (le_max_left _ _)⟩

include hc in
private theorem rapid_start : RapidFam (startLaws C Cl cl b c) (fun i => massJet i.ε i.g i.lam i.R) 2 := fun n hn N => by
  have hμ := laws (C := C) (Cl := Cl) (b := b) (c := c) hcl
  obtain ⟨C', hC'⟩ := (((rapid_pairJet hμ kernels).const_mul fun i hi => (factors hc hi).1).add ((rapid_eulerJet hμ.rapid).const_mul fun i hi => (factors hc hi).2)) n hn N
  refine ⟨C', fun i hi => ⟨(hC' i hi).nonneg, fun A hA h hh x j => ?_⟩⟩
  change |massJet i.ε i.g i.lam i.R n h (deltas x)| ≤ _
  rw [rep hi hn (isSource_of_growsBy hh) (finite_deltas x)]
  exact (hC' i hi).bound A hA h hh x j

private theorem linear_start {i : LawIndex} (hi : i ∈ startLaws C Cl cl b c) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) : IsLinearAt (massJet i.ε i.g i.lam i.R) l h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hμ := laws (C := C) (Cl := Cl) (b := b) (c := c) hcl
  have hW (n : ℕ) : IsLinearAt (logJet i.law) (n + 1) h := (hμ.jet i hi).linear (n + 1) (Nat.le_add_left 1 n) h hh
  have h1 := linear_tsum (fun y => linear_sourceTerm (hW (m + 1)) y) fun x => (majorized_sourceTerm hμ.rapid).summable hi (Nat.le_add_left 1 m) hh x
  have h2 : LinearDir fun q : Fin (m + 1) → Field => eulerJet (logJet i.law) (m + 1) h q := linearDir_add (linearDir_const_mul (hW m) _) h1.2
  exact linearDir_congr (linearDir_add (linearDir_const_mul (linear_pairJet hμ kernels hi hl hh) (massA i.g i.lam)) (linearDir_const_mul h2 (massB i.g i.lam))) fun q hq => rep hi hl hh hq

include hc in
/-- The derivatives of `-∂_λ log Z_R` of the orders `1,…,4` have norms with a common bound. -/
private theorem exists_start_bound (hb : 1 ≤ b) : ∃ D : ℝ, ∀ i ∈ startLaws C Cl cl b c, ∀ j ∈ Set.Icc 1 4, jetNorm i.ε i.R (massJet i.ε i.g i.lam i.R) j ≤ ENNReal.ofReal D := by
  have key (k : ℕ) : ∃ D : ℝ, ∀ i ∈ startLaws C Cl cl b c, jetNorm i.ε i.R (massJet i.ε i.g i.lam i.R) (k + 1) ≤ ENNReal.ofReal D := by
    obtain ⟨I, _, h1⟩ := exists_jetNorm_bound k (N := 400 + 4 * k) (p := 2) le_rfl (by omega) hb
    obtain ⟨C', hC'⟩ := rapid_start (C := C) (Cl := Cl) (b := b) hcl hc (k + 1) (Nat.le_add_left 1 k) (400 + 4 * k)
    exact ⟨C' * I, fun i hi => h1 i.ε hi.1.1.1 i.R hi.1.2.2 _ C' (fun h hh => linear_start hcl hi (Nat.le_add_left 1 k) hh)
      (isInvariantJet_massJet hi.1.1 hi.1.2.1.param (one_pos.trans_le hi.1.2.2.1) (hi.1.2.1.chi i.R rfl)) (hC' i hi)⟩
  choose D hD using key
  refine ⟨∑ k ∈ range 4, |D k|, fun i hi j hj => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
  have hk : k ∈ range 4 := mem_range.2 (by have := hj.2; omega)
  exact (hD k i hi).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (single_le_sum (f := fun k => |D k|) (fun _ _ => abs_nonneg _) hk)))

end

/-- For `g < ∞` the derivative is `½ ∑_x E_h[φ(x)²]`, through the derivatives in the source. -/
private theorem massJet_diagonal {g : ℝ≥0∞} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : g ≠ ⊤) {C : ℝ} {Cl cl : ℕ → ℝ} (hR : 1 ≤ R) (H : LawBounds ε g lam C Cl cl {R}) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) :
    (Summable fun x : Site => pairMeanDeriv ε g lam R x x l h q) ∧ massJet ε g lam R l h q = (1 / 2) * ∑' x : Site, pairMeanDeriv ε g lam R x x l h q := by
  have hμ := lawFam_length hε H (b := R) fun t (ht : t = R) => ⟨hR.trans_eq ht.symm, ht.le⟩
  have hP : FastFam ({R} : Set ℝ) fun t => massKernel ε g t := fastFam_massKernel (εs := fun _ => ε) (gs := fun _ => g) (Rs := id) R (fun _ _ => hε) fun t (ht : t = R) => ⟨hR.trans_eq ht.symm, ht.le⟩
  have hs := summable_pairTerm hμ hP (r := R) rfl hl hh hq
  have e (y : Site × Site) : pairTerm (massKernel ε g R) (cutLaw ε g lam R) y l h q = if y.1 = y.2 then pairMeanDeriv ε g lam R y.1 y.1 l h q else 0 := by
    have e0 : massKernel ε g R = Pi.single 0 1 := ite_eq_right hg
    rw [pairTerm, e0]
    split_ifs with hy
    · rw [← hy, sub_self, Pi.single_eq_same, one_mul]
      rfl
    · rw [Pi.single_eq_of_ne (sub_ne_zero.2 hy), zero_mul]
  have hi : Function.Injective fun x : Site => (x, x) := fun x y hxy => (Prod.ext_iff.1 hxy).1
  refine ⟨(hs.comp_injective hi).congr fun x => by rw [Function.comp_apply, e, ite_eq_left rfl], ?_⟩
  rw [massJet_eq hε H.param hR (H.chi R rfl) hh hl hq, pairJet, tsum_congr e, tsum_diagonal fun x => pairMeanDeriv ε g lam R x x l h q]
  simp only [massA, massB, hg, ite_false]
  ring

end SourceFlow

open SourceFlow Transfer

/-- **The derivative in the mass at the first length.** -/
theorem massJetAtStart_of (_h : Phi44Eps.LinearEquation.partLoss.Stmt) : Phi44Eps.MassJetAtStart.Stmt := by
  filter_upwards [exists_lawBounds] with Cw hCw
  obtain ⟨C, Cl, cl, hK⟩ := hCw
  refine (hK.and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono fun K _ h => ?_
  obtain ⟨⟨hR1, ε₀, hε₀, h⟩, ⟨_, hδ⟩, -, -⟩ := h
  have hR0 := one_pos.trans_le hR1
  obtain ⟨c, hc, C₀, _, hspin⟩ := MassDerivative.exists_spin_bounds hR1 K.Cw
  by_cases hcl : ∀ l, 0 < cl l
  swap
  · refine ⟨0, ε₀, hε₀, fun ε hε0 hε g lam hgb hw => absurd ?_ hcl⟩
    exact ((h ε hε0.le hε).2 g lam hgb {K.Rstar} (fun t (ht : t = _) => ht ▸ hw) (fun t (ht : t = _) s hs => le_antisymm (ht ▸ hs.2) hs.1) fun t (ht : t = _) => ht.ge).pos
  obtain ⟨D, hD⟩ := exists_start_bound (C := C) (Cl := Cl) hcl hc hR1
  refine ⟨D, min ε₀ (1 / 10), lt_min hε₀ (by norm_num), fun ε hε0 hε g lam hgb hw => ?_⟩
  obtain ⟨hε', h⟩ := h ε hε0.le (hε.trans_le (min_le_left _ _))
  have hp : IsFlowParam ε g lam := ⟨hε0.le, (hε.trans_le (min_le_right _ _)).le, hgb⟩
  refine ⟨hD ⟨ε, g, lam, K.Rstar⟩ ⟨⟨hε', ?_, hR1, le_rfl⟩, fun hg => ?_⟩, fun hg R hR hwR l hl k hk q hq => ?_⟩
  · exact h g lam hgb {K.Rstar} (fun t (ht : t = _) => ht ▸ hw) (fun t (ht : t = _) s hs => le_antisymm (ht ▸ hs.2) hs.1) fun t (ht : t = _) => ht.ge
  · have h1 := (hspin ε g lam hp hw.chi_lt_top (hw.mass.trans hδ) hw.bounds.profile).1
    change g = ⊤ at hg
    subst hg
    rwa [twoPoint_zero_ising hε' (neg_pos.1 (hgb.2 rfl)) hR0] at h1
  · have H := h g lam hgb (Set.Icc K.Rstar R) hwR (fun t ht s hs => ⟨hs.1, hs.2.trans ht.2⟩) fun t ht => ht.1
    exact massJet_diagonal hε' hg.ne (hR1.trans hR) (H.subset (Set.singleton_subset_iff.2 ⟨hR, le_rfl⟩)) hl hk hq

end Phi44Eps.Proofs
