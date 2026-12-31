module

public import SigmaModel.Proofs.Cost.Tuples.Count
public import SigmaModel.Proofs.Cost.Tuples.Subdivision
public import SigmaModel.Proofs.Cost.Tuples.TileCost

/-! # `CostHigherSpatialRecurrence` (L4776–L4783). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
open CostTuples

private theorem separated_product (tiles : LocTileMoment.Stmt)
    (bounds : FormCalc.TraceRatioBounds.Stmt)
    {n s k v W : ℕ} [NeZero k] [NeZero W] [NeZero (2 * W)]
    (hn : 3 ≤ n) (hs : 0 < s) (hW : 2 ≤ W) (hv : 0 < v) (hsize : 2 * s * (v + 1) < W)
    {β P h A₄ : ℝ} (hβ : 0 < β) (hP : IsPressure n β P) (hh : 0 < h) (hA₄ : 0 ≤ A₄)
    (h₄ : ∀ a : Site (2 * W) (2 * W), eLpNorm
      (FormCalc.traceRatio (n := n) β h a v) 4 (torusLaw β (2 * W) (2 * W) n) ≤
        ENNReal.ofReal A₄)
    (c : Fin s → Site (2 * k * W) (2 * k * W))
    (hfar : ∀ i j, i ≠ j → 4 * W < siteMaxDist (c i) (c j)) :
    (∫ η, ∏ i, FormCalc.traceRatio β h (c i) v η ∂torusLaw β (2 * k * W) (2 * k * W) n) ≤
      (Real.exp (excess n β P (2 * W) (2 * W) / 4) * A₄) ^ s := by
  classical
  have hW' : 0 < W := by omega
  have hWR : W ≤ 2 * k * W := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  obtain ⟨o, z, r, hz, hr⟩ := separated_tile_placement hsize c hfar
  let I := Finset.univ.image z
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let j : Site (2 * k) (2 * k) → Fin s := Function.invFun z
  have hj (i : Fin s) : j (z i) = i := Function.leftInverse_invFun hz i
  let F (u : Site (2 * k) (2 * k)) :=
    tileChildTest (n := n) hW' β h v (r (j u)).1 (r (j u)).2
  have hAdm (u) (_ : u ∈ I) : (F u).IsAdmissible :=
    tileChildTest_admissible bounds hW' (by omega) hβ hh hv _ _
  have ht := tiles n hn β P hβ hP k k W hW o I F hAdm
  dsimp only at ht
  have hleft (η : Config (Site (2 * k * W) (2 * k * W)) n) :
      (∏ u ∈ I, F u (locTileView W (squareCorner o (W * u.1.val) (W * u.2.val))
        false false η)) = ∏ i, FormCalc.traceRatio β h (c i) v η := by
    rw [Finset.prod_image hz.injOn]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show F (z i) = tileChildTest hW' β h v (r i).1 (r i).2 by simp only [F, hj]]
    exact (tileChildTest_eq hW' hWR β h _ _ _ (hr i).1 (hr i).2.1 η).trans
      (congrArg (fun a => FormCalc.traceRatio β h a v η) (hr i).2.2.symm)
  simp_rw [← hleft]
  refine ht.trans ?_
  have hFactor (u : Site (2 * k) (2 * k)) :
      (eLpNorm (fun q => F u (locTileView W 0 false false q)) 4
        (torusLaw β (2 * W) (2 * W) n)).toReal ≤ A₄ := by
    have he (q : Config (Site (2 * W) (2 * W)) n) :
        F u (locTileView W 0 false false q) =
          FormCalc.traceRatio β h (squareCorner 0 (r (j u)).1 (r (j u)).2) v q :=
      tileChildTest_eq hW' (by omega) β h 0 _ _ (hr (j u)).1 (hr (j u)).2.1 q
    simp_rw [he]
    have hN := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (h₄ (squareCorner 0 (r (j u)).1 (r (j u)).2))
    rwa [ENNReal.toReal_ofReal hA₄] at hN
  calc
    _ ≤ ∏ _u ∈ I, Real.exp (excess n β P (2 * W) (2 * W) / 4) * A₄ :=
      Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
        (fun u _ => mul_le_mul_of_nonneg_left (hFactor u) (Real.exp_pos _).le)
    _ = _ := by simp [I, Finset.card_image_of_injective _ hz]

theorem CostHigherSpatialRecurrence.proof_of (boxCost : FormCalc.BoxCost.Stmt)
    (costSub : FormCalc.CostSub.Stmt) (bounds : FormCalc.TraceRatioBounds.Stmt)
    (tiles : LocTileMoment.Stmt) : CostHigherSpatialRecurrence.Stmt := by
  classical
  intro n s hn hs
  obtain ⟨C, hC, hCount⟩ := CostHigherTupleCount.proof s
  refine ⟨C, hC, ?_⟩
  intro R u v W _ _ hR hW hv hvW hWu huR hsize β P h h' Aₛ A₄
    hβ hP hh' hh hAₛ hA₄ hₛ h₄ a
  have : NeZero W := ⟨by omega⟩
  have ⟨k, hk⟩ := hWu.trans huR
  have hRk : R = 2 * k * W := by rw [hk]; ac_rfl
  clear hk
  subst R
  have : NeZero k := ⟨fun h => by simp [h] at hR⟩
  have hs' : 0 < s := by omega
  have hvu : v ∣ u := hvW.trans ((Nat.dvd_mul_left W 2).trans hWu)
  let m := u / v
  have hum : v * m = u := by simpa [m, Nat.mul_comm] using Nat.div_mul_cancel hvu
  have hu : 0 < u := Nat.pos_of_dvd_of_pos huR (by omega)
  have hm : 0 < m := by
    by_contra! hm
    simp [Nat.eq_zero_of_le_zero hm] at hum
    omega
  have huv : v * m ≤ 2 * k * W := by
    rw [hum]
    exact Nat.le_of_dvd (by omega) huR
  let F (i : Fin m × Fin m) := FormCalc.traceRatio (n := n) β h' (childSquareCorner a v i) v
  let close (Z : Fin s → Fin m × Fin m) :=
    ∃ i j : Fin s, i ≠ j ∧
      siteMaxDist (childSquareCorner a v (Z i)) (childSquareCorner a v (Z j)) ≤ 4 * W
  have hcou : ((Finset.univ.filter close).card : ℝ) ≤
      C * ((W : ℝ) / u) ^ 2 * ((m : ℝ) ^ 2) ^ s := hCount _ u v W hR hv hvW hWu huR a
  have hcard : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [pow_two]
  let D := Real.exp (excess n β P (2 * W) (2 * W) / 4) * A₄
  have hb (i : Fin m × Fin m) :=
    (bounds n _ _ (by omega) β hβ (childSquareCorner a v i) v hv).1 h' hh'
  have hclose Z (_ : close Z) :
      (∫ η, ∏ i, F (Z i) η ∂torusLaw β (2 * k * W) (2 * k * W) n) ≤ Aₛ ^ s :=
    integral_product_le hs' (fun i => F (Z i)) (fun i => (hb _).1) (fun i => (hb _).2.1)
      hAₛ (fun i => hₛ (childSquareCorner a v (Z i)))
  have hshift : 2 * s * (v + 1) < W := by
    have hlt : 2 * (v + 1) < 8 * (v + 2) := by omega
    have hlt' : 2 * s * (v + 1) < 8 * s * (v + 2) := by
      simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
        Nat.mul_lt_mul_of_pos_left hlt hs'
    exact hlt'.trans_le hsize
  have hfar Z (hZ : ¬close Z) :
      (∫ η, ∏ i, F (Z i) η ∂torusLaw β (2 * k * W) (2 * k * W) n) ≤ D ^ s :=
    separated_product tiles bounds hn hs' hW hv hshift hβ hP hh' hA₄ h₄
      (fun i => childSquareCorner a v (Z i))
      (fun i j hij => lt_of_not_ge fun le => hZ ⟨i, j, hij, le⟩)
  have hav := average_power_le (μ := torusLaw β (2 * k * W) (2 * k * W) n)
    (by rw [hcard]; positivity) s F (fun i => (hb i).1) (fun i => (hb i).2.1)
    close Aₛ D (by dsimp [D]; positivity) hclose hfar
  dsimp only at hav
  simp only [hcard, Nat.cast_pow] at hav
  have hdiv := (div_le_iff₀ (pow_pos (pow_pos (Nat.cast_pos.mpr hm) 2) s)).2 hcou
  have hsub := subdivision_moment boxCost costSub bounds hn hm hv huv hβ hh' hh a (s := s)
  dsimp only at hsub
  rw [hum] at hsub
  calc
    _ ≤ _ := hsub
    _ ≤ _ := hav
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hdiv (pow_nonneg hAₛ s)) le_rfl

end SigmaModel
