module

public import SigmaModel.Proofs.Step.Orbit.GoodSampleData
public import SigmaModel.Proofs.Step.Orbit.FiniteRelative
public import SigmaModel.Proofs.Step.Orbit.RelativeGeometry
public import SigmaModel.Proofs.Step.Orbit.PlaneRegular
public import SigmaModel.Proofs.Step.Orbit.DeterministicBudget

/-! One key of the zero-noise orbit in the original graph's fixed chart,
with the finite prediction error and the margin for Taylor expansion
(L1833–L1839, L1859). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter OrbitSupport OrbitDomination MovedLongAux
open scoped Topology Matrix

open Classical in
theorem deterministic_key_array (n r : ℕ) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ {𝕜 : Type} [RCLike 𝕜] (X₀ : StepData)
        (x : Lattice) (Q : Finset Lattice) (E : Finset (EdgeOf Lattice))
        (f : Config Lattice n → 𝕜) (N A B T : ℝ) (m : ℕ)
        (V : Config Lattice n) (Arot : Fin m → Lattice → Skew n)
        (γ : Bool × Bool × Bool) (S : Finset Lattice) {A₀ : ℕ → ℝ},
      let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
      let Qγ := Q.image (turnAt γ x)
      let Eγ := E.image (turnEdgeAt γ x)
      let fγ := fun q => f fun y => q (turnAt γ x y)
      let U := fun t => rotateSpins Arot t V
      let e₀ := V (X₀.g.index x)
      let p := fun t y => X.predicted (meanState X x Qγ (U t)) y
      X₀.g.IsRegular A₀ → 0 < X.u → X.u ≤ 1 → 0 < X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      A ≤ δ → 0 ≤ B → 0 ≤ T → Periods.plane.IsTermAt r X₀.u x Q E f N →
      (∀ y, ContDiff ℝ 8 (fun t => (U t y : Amb n))) →
      (∀ y : angleSites X x Qγ, ‖X.mu (meanState X x Qγ (U 0)) y‖ < 1) →
      (∀ y : angleSites X x Qγ,
        LiftFlatScore.JetAt r (fun t => (p t y : Amb n) - e₀) 0 A ∧
        LiftFlatScore.JetAt r (fun t => (X.parent (U t) y : Amb n) - e₀) 0 A) →
      (∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Qγ),
        (∀ b : EdgeOf Lattice, endWeight X.g X.T X.T' b Y ≠ 0 →
          ‖X.T.diff (movedSample X x Qγ (U 0) 0) b‖ < X.u / 8) ∧
        ∀ y ∈ X.sites {Y}, X.turnSq (U 0) (movedSample X x Qγ (U 0) 0) y <
          (X.Kc * X.u / 2) ^ 2) →
      (∀ y, Summable fun Y => |X₀.O.pred y Y|) →
      (∀ y ∈ insert x ((Periods.plane.sites E).image (turnAt γ x)),
        LiftFlatScore.JetAt r (fun t => (p t y : Amb n) -
          ∑' Y, X₀.O.pred y Y • (U t Y : Amb n)) 0 B) →
      (∀ y ∈ insert x ((Periods.plane.sites E).image (turnAt γ x)),
        LiftFlatScore.JetAt r (fun t => ∑' Y,
          (if Y ∈ S.image (fun z => X₀.g.index x + z) then 0 else X₀.O.pred y Y) •
            (U t Y : Amb n)) 0 T) →
      let I := Periods.plane.sites E
      let w (y : Lattice) := min 1 (X.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8)
      let q := fun t y => movedSample X x Qγ (U t) 0 (turnAt γ x y)
      let z := fun t (i : I) => (w i)⁻¹ • tang (e₀ : Amb n)
        (poleRotation (q t x) e₀ (q t i : Amb n))
      let v := fun Y t => tang (e₀ : Amb n) (U t (X₀.g.index x + Y) : Amb n)
      let d := fun t (i : I) =>
        (w i)⁻¹ • ∑ Y ∈ S, predArray X₀.g X₀.O.pred x (turnAt γ x i - x) Y • v Y t
      LiftFlatScore.JetAt r (fun t => z t - d t) 0 (R * A ^ 2 / X.u + 2 * (B + T) / X.u) ∧
      ((fun t => X.movedIntegrand x Qγ Eγ fγ (U t) 0) =ᶠ[𝓝 0] fun t =>
        f (anchoredChart I e₀ w (z t))) ∧
      (∀ i : I, ‖w i • tang (e₀ : Amb n) (z 0 i)‖ ≤ 1 / 2) ∧
      ∀ k, ∀ hk : k ∈ E,
        let i : I := ⟨k.1, graph_start_mem Periods.plane E k hk⟩
        let i' : I := ⟨Periods.plane.tip k, graph_tip_mem Periods.plane E k hk⟩
        ‖w i' • tang (e₀ : Amb n) (z 0 i') - w i • tang (e₀ : Amb n) (z 0 i)‖ ≤ X.u / 2 := by
  classical
  obtain ⟨δ, hδ, hdata⟩ := good_sample_data n r
  obtain ⟨δ', R, hδ', hR, hsample⟩ := sample_array_expansion n r
  refine ⟨min δ δ', R, lt_min hδ hδ', hR, ?_⟩
  intro 𝕜 _ X₀ x Q E f N A B T m V Arot γ S A₀ X Qγ Eγ fγ U e₀ p
    hg hu hu1 hKc hcap hA hB hT hf hU hμ hfields hmarg hrow herr htail I w q z v d
  have hfγ := turn_term hf γ
  have hc := FormalContraction.plane_coarse X₀.g
  have hsample₀ := hdata X x Qγ Eγ fγ N A U e₀ 0 hg hc hu hKc hcap
    (hA.trans (min_le_left _ _)) hfγ hU hμ (fun y => ⟨(hfields y).1, (hfields y).2, by
      change ‖X.eps • (WithLp.toLp 2 (0 : Fin n → ℝ) : Amb n)‖ ≤ A
      simpa using (hfields y).1.nonneg⟩) hmarg
  have hsite (y : Lattice) (hy : y ∈ I) : turnAt γ x y ∈ Periods.plane.sites Eγ := by
    rw [turn_sites]
    exact Finset.mem_image_of_mem _ hy
  have hang (y : Lattice) (hy : y ∈ I) : turnAt γ x y ∈ angleSites X x Qγ :=
    site_mem_angle X x Qγ hg.lawful hc (hfγ.supp.2.1 (hsite y hy))
  let p' := fun t y => p t (turnAt γ x y)
  let e' := fun t y => X.parent (U t) (turnAt γ x y)
  have hsample' := hsample Periods.plane x Q E f q p' e' e₀ (fun _ => 0) X.u N A hu hu1
    (hA.trans (min_le_right _ _)) hf (fun y hy => by
      let i : angleSites X x Qγ := ⟨turnAt γ x y, hang y hy⟩
      refine ⟨(hfields i).1, (hfields i).2, by simpa using (hfields i).1.nonneg, ?_⟩
      simpa only [Pi.zero_apply, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl,
        WithLp.toLp_zero, smul_zero, add_zero] using hsample₀.1 i)
  have hsa : LiftFlatScore.JetAt r
      (fun t => z t - fun i : I => (w i)⁻¹ • tang (e₀ : Amb n)
        ((p t (turnAt γ x i) : Amb n) - p t x)) 0 (R * A ^ 2 / X.u) := by
    have hz : (fun i : I => (w i)⁻¹ • tang (e₀ : Amb n) ((0 : Amb n) - 0)) = 0 := by
      funext i
      simp [tang]
    have h : LiftFlatScore.JetAt r
        (fun t => z t - (fun i : I => (w i)⁻¹ • tang (e₀ : Amb n)
          ((p t (turnAt γ x i) : Amb n) - p t (turnAt γ x x))) -
          (fun i : I => (w i)⁻¹ • tang (e₀ : Amb n) (0 - 0))) 0 (R * A ^ 2 / X.u) :=
      hsample'.1
    rw [hz, turnAt_self] at h
    simpa only [sub_zero] using h
  have hwn (i : I) : X.u ≤ w i := le_min hu1
    (le_mul_of_one_le_right hu.le (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have hrel := finite_relative_error X₀.g X₀.O.pred x I S γ (fun i => w i) e₀
    (fun t y => (p t y : Amb n)) U X.u B T hu hwn hB hT hrow herr htail
  have hclose (y : Lattice) (hy : y ∈ I) : ‖(q 0 y : Amb n) - e₀‖ ≤ 1 / 4 :=
    hsample₀.2.1 ⟨turnAt γ x y, hang y hy⟩
  have hgeo := relative_geometry Periods.plane E x (q 0) e₀ w hf.supp.1
    (fun y hy => hu.trans_le (hwn ⟨y, hy⟩)) hclose
  have hchord (k : EdgeOf Lattice) (hk : k ∈ E) : ‖Periods.plane.diff (q 0) k‖ ≤ X.u / 2 := by
    rw [show q 0 = (fun y => movedSample X x Qγ (U 0) 0 (turnAt γ x y)) from rfl, turn_diff_norm]
    exact hsample₀.2.2.1 _ (Finset.mem_image_of_mem _ hk)
  refine ⟨?_, hsample₀.2.2.2.trans hsample'.2, hgeo.1,
    fun k hk => (hgeo.2 k hk).trans (hchord k hk)⟩
  have he : (fun t => z t - d t) =
      fun t => (z t - (fun i : I => (w i)⁻¹ • tang (e₀ : Amb n)
        ((p t (turnAt γ x i) : Amb n) - p t x))) +
        ((fun i : I => (w i)⁻¹ • tang (e₀ : Amb n)
          ((p t (turnAt γ x i) : Amb n) - p t x)) - d t) := by
    funext t
    abel
  rw [he]
  exact hsa.add hrel

end SigmaModel.Orbit
