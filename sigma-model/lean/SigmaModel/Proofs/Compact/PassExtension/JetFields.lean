module

public import SigmaModel.Proofs.Compact.PassExtension.Read
public import SigmaModel.Proofs.Compact.Covariance.Distance
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Obs.Jets.InverseJet
public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Tools.Jet.Products

/-! Uniform jets of normalized spin reads and centres, for CompactPassJets P2:L1510. -/

public section

namespace SigmaModel.CompactPass
open Compact LiftFlatScore CompactLocalCentres Filter Set
open scoped Topology

variable {g : Grid} {n : ℕ}

theorem readSites_norm_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (f : Y → X) :
    ‖readSites (n := n) f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun y => norm_le_pi_norm w (f y)

theorem jet_readSites {X Y F : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Y → Amb n) → F} {w : X → Amb n} {B : ℝ} (f : Y → X)
    (h : JetAt 9 u (readSites f w) B) :
    JetAt 9 (u ∘ readSites f) w (((9 : ℕ).factorial : ℝ) * B) := by
  have hL := readSites_norm_le (n := n) f
  -- The exact linear pullback estimate has no dependence on values of the other coordinates.
  have ha := JetAt.affine (L := readSites f) (a := 0) (x := w) (g := u)
    (by simpa using h : JetAt 9 u (0 + readSites f w) B)
  apply (ha.congr (g := u ∘ readSites f) (by simp [Function.comp_def])).mono
  rw [max_eq_left hL]
  simp only [one_pow, mul_one]
  exact le_mul_of_one_le_left h.nonneg (by norm_num)

theorem uniform_spin_jets (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid) (w : Joint g n), (∀ i, ‖w i‖ = 1) →
      (∀ x, JetAt 9 (fun z : Joint g n => fineSpin z x) w B) ∧
      ∀ Y, JetAt 9 (fun z : Joint g n => coarseSpin z Y) w B := by
  obtain ⟨B, hB, h⟩ := JetAt.compact (r := 9) (f := @hat n)
    (isCompact_sphere (0 : Amb n) 1)
    (fun z hz => (hat_at (norm_ne_zero_iff.mp (by
      have : ‖z‖ = 1 := by simpa using hz
      rw [this]; norm_num))).of_le (by simp))
  refine ⟨((9 : ℕ).factorial : ℝ) * B, by norm_num [Nat.factorial]; linarith, ?_⟩
  intro g w hw
  have hw' : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => (hw i).le)
  have hf (i : g.X ⊕ g.Y) :
      JetAt 9 (fun z : Joint g n => hat (z i)) w (((9 : ℕ).factorial : ℝ) * B) := by
    let L : Joint g n →L[ℝ] Amb n := ContinuousLinearMap.proj i
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z => by simpa [L] using norm_le_pi_norm z i
    have hp := (JetAt.linear (r := 9) L w).mono
      (show ‖L‖ * max 1 ‖w‖ ≤ 1 by simpa [max_eq_left hw'] using hL)
    have hz : L w ∈ Metric.sphere (0 : Amb n) 1 := by simpa [L] using hw i
    simpa [Function.comp_def, L] using hp.comp (h _ hz)
  exact ⟨fun x => hf (.inl x), fun Y => hf (.inr Y)⟩

theorem unitSpin_eq {z : Amb n} (hz : ‖z‖ = 1) (hne : z ≠ 0) :
    (unitSpin z hne : Amb n) = z := by simp [unitSpin, hat, hz]

theorem uniform_centre_jets (n : ℕ) (η : ℝ) (hη : 0 < η) (Ader : ℕ → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid) (D : RawData g n),
      (∀ m ≤ 9, g.CentreJetBound (4 * D.d.τ) (Ader m) η D.S m) →
      ∀ w : Joint g n, (∀ i, ‖w i‖ = 1) →
      coarseRead w ∈ ambientChart (chart (4 * D.d.τ)) →
      ∀ x, JetAt 9 (fun z : Joint g n => D.centreSpin z x) w B := by
  classical
  obtain ⟨K, hK, hmass⟩ := CompactCovarianceAux.expMass (c := η / 9) (by positivity)
  let B := 1 + ∑ m ∈ Finset.range 10, |Ader m| * (max 1 K) ^ 9
  have hB : 1 ≤ B := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
  refine ⟨((9 : ℕ).factorial : ℝ) * B, by norm_num [Nat.factorial]; linarith, ?_⟩
  intro g D hS w hw hwchart x
  obtain ⟨hne, hchart⟩ := hwchart
  let V : Config g.Y n := fun Y => unitSpin (coarseRead w Y) (hne Y)
  have hV : V ∈ chart (4 * D.d.τ) := hchart
  have hco : (fun Y => (V Y : Amb n)) = coarseRead w := by
    funext Y
    exact unitSpin_eq (hw (.inr Y)) (hne Y)
  let F := normalizedExtension (fun V => (D.S V x : Amb n))
  have hF : JetAt 9 F (coarseRead w) B := by
    refine ⟨(D.centre.2.2 x |>.contDiffAt
      ((isOpen_ambientChart _ (isOpen_chart _)).mem_nhds ⟨hne, hchart⟩)).of_le (by simp), ?_⟩
    intro m hm
    by_cases hm0 : m = 0
    · subst m
      rw [norm_iteratedFDeriv_zero, ← hco]
      unfold F
      rw [normalizedExtension_coe]
      simp
      exact hB
    · let T := iteratedFDeriv ℝ m F (coarseRead w)
      have hterm (I : Fin m → g.Y) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
          ‖T (fun i => Pi.single (I i) (v i))‖ ≤
            |Ader m| * ∏ i, Real.exp (-(η / 9) * (siteDist (g.index x) (I i) : ℝ)) := by
        have hh := hS m hm V hV x m (by omega) le_rfl I v hv
        have he : jet (fun W => (D.S W x : Amb n)) V I v =
            T (fun i => Pi.single (I i) (v i)) := by
          unfold jet T F
          rw [hco]
        rw [he] at hh
        have hd := sum_dist_le_card_diameter (g.index x) I
        have hd' : ∑ i, (siteDist (g.index x) (I i) : ℝ) ≤
            9 * (diameter (Fin.cons (g.index x) I) : ℝ) := by
          exact_mod_cast hd.trans (Nat.mul_le_mul_right _ hm)
        refine hh.trans (mul_le_mul (le_abs_self _) ?_ (Real.exp_nonneg _) (abs_nonneg _))
        rw [← Real.exp_sum, ← Finset.mul_sum]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hb : ‖T‖ ≤ |Ader m| * (max 1 K) ^ 9 := by
        apply ObsJets.multilinear_norm_le (by positivity)
        intro v hv
        have hv' : v = fun i => ∑ Y : g.Y, Pi.single Y (v i Y) := by
          funext i Y
          simp [Pi.single_apply]
        calc
          ‖T v‖ = ‖T (fun i => ∑ Y : g.Y, Pi.single Y (v i Y))‖ := by
            rw [← hv']
          _ ≤ ∑ I : Fin m → g.Y, ‖T (fun i => Pi.single (I i) (v i (I i)))‖ := by
            rw [T.map_sum_finset, Fintype.piFinset_univ]
            exact norm_sum_le _ _
          _ ≤ ∑ I : Fin m → g.Y, |Ader m| *
              ∏ i, Real.exp (-(η / 9) * (siteDist (g.index x) (I i) : ℝ)) := by
            apply Finset.sum_le_sum
            intro I _
            exact hterm I _ (fun i => (norm_le_pi_norm (v i) (I i)).trans (hv i))
          _ = |Ader m| * (∑ Y : g.Y, Real.exp (-(η / 9) *
              (siteDist (g.index x) Y : ℝ))) ^ m := by
            rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin m) (Y : g.Y) =>
              Real.exp (-(η / 9) * (siteDist (g.index x) Y : ℝ)))]
            simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
              ((hmass g.coarse (g.index x)).trans (le_max_right _ _)) m).trans
              (pow_le_pow_right₀ (le_max_left _ _) hm)
      refine hb.trans ?_
      have hh := Finset.single_le_sum (s := Finset.range 10)
        (f := fun i => |Ader i| * (max 1 K) ^ 9)
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : m < 10))
      exact hh.trans (by dsimp [B]; linarith)
  exact jet_readSites (Sum.inr : g.Y → g.X ⊕ g.Y) hF

end SigmaModel.CompactPass


