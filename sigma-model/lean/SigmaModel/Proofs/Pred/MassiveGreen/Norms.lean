module

public import SigmaModel.Proofs.Pred.MassiveGreen.Pointwise
public import SigmaModel.Proofs.Pred.MassiveGreen.ShellNorms

/-!
# CutMassiveGreen
P2:L2423–2427. Sum the dyadic pointwise bounds.
-/

public section

namespace SigmaModel

open MassiveGreen SigmaModel.Pred

private theorem dyadic_log (L : ℕ) (hL : 2 ≤ L) :
    (2:ℝ)^(Nat.log 2 L + 1) ≤ 2*L ∧
    (Nat.log 2 L + 1 : ℕ) ≤ Real.log (2*L) / Real.log 2 := by
  have hpow := Nat.pow_log_le_self 2 (by omega : L ≠ 0)
  have h : (2:ℝ)^(Nat.log 2 L + 1) ≤ 2*L := by
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast hpow
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨h, (le_div_iff₀ hl).mpr ?_⟩
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h

private theorem massiveGreen_of_pointwise (pointwise : CutMassiveGreenPointwise.Stmt) :
    CutMassiveGreen.Stmt := by
  intro c B rate hc hB hr
  obtain ⟨a,D,ha,hD,h⟩ := pointwise c B rate hc hB hr
  let C := 40*D + 48*D^2/Real.log 2 + 16*D/Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨a,C,ha,hC,?_⟩
  intro L hL κ hκ
  obtain ⟨G,hG,hp⟩ := h L hL κ hκ
  refine ⟨G,hG,?_⟩
  let N := Nat.log 2 L+1
  let w (x : Lattice) := Real.exp (a*stepNorm x/L)
  have hLp : 0 < (L:ℝ) := by positivity
  obtain ⟨hpow,hlog⟩ := dyadic_log L hL
  have hpt (ds : List (Fin 2)) (hj : ds.length ≤ 2) (x : Lattice) :
      w x * |latticeDiff ds G x| ≤ D * shellSum ds.length N x := by
    have hex : w x * Real.exp (-a * stepNorm x/L) = 1 := by
      dsimp [w]
      rw [← Real.exp_add]
      rw [show a*(stepNorm x:ℝ)/L + -a*stepNorm x/L = 0 by ring, Real.exp_zero]
    have hh : w x * (D * Real.exp (-a * stepNorm x/L)) = D := by
      rw [mul_left_comm, hex, mul_one]
    calc
      _ ≤ w x * (D * Real.exp (-a * stepNorm x/L) *
          ∑ k ∈ Finset.range N, (((2:ℝ)^k)⁻¹)^ds.length /
            (1+((2:ℝ)^k)⁻¹*stepNorm x)^4) :=
        mul_le_mul_of_nonneg_left (hp ds hj x) (Real.exp_nonneg _)
      _ = _ := by
        rw [← mul_assoc, hh]
        congr 1
        unfold shellSum shell radius
        apply Finset.sum_congr rfl
        intro k hk
        simp only [div_eq_mul_inv, inv_pow]
  have hmass (ds : List (Fin 2)) (hj : ds.length ≤ 2) :
      Summable (fun x => w x * |latticeDiff ds G x|) :=
    ((shellSum_summable ds.length N).mul_left D).of_nonneg_of_le
      (fun _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) (hpt ds hj)
  have hsquare (ds : List (Fin 2)) (hj : ds.length ≤ 2) :
      Summable (fun x => (w x * latticeDiff ds G x)^2) ∧
        (∑' x, (w x * latticeDiff ds G x)^2) ≤
          D^2 * ∑' x, shellSum ds.length N x ^ 2 := by
    have hs (x : Lattice) : (w x * latticeDiff ds G x)^2 ≤
        D^2 * shellSum ds.length N x^2 := by
      have hs := hpt ds hj x
      have hDpos : 0 ≤ D * shellSum ds.length N x :=
        mul_nonneg hD.le (Finset.sum_nonneg fun k _ => shell_nonneg _ _ _)
      rw [← mul_pow, ← sq_abs]
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      gcongr
    have hsum := (shellSum_square_summable ds.length N).mul_left (D^2)
    have hsum' := hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hs
    exact ⟨hsum', (hsum'.tsum_le_tsum hs hsum).trans_eq tsum_mul_left⟩
  have hsum (ds : List (Fin 2)) (hj : ds.length ≤ 2) :
      (∑' x, w x * |latticeDiff ds G x|) ≤ D * ∑' x, shellSum ds.length N x := by
    rw [← tsum_mul_left]
    exact (hmass ds hj).tsum_le_tsum (hpt ds hj) ((shellSum_summable _ _).mul_left _)
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hlogpos : 0 ≤ Real.log (2*L) := Real.log_nonneg (by nlinarith)
  have hD₁ : 0 ≤ 48*D^2/Real.log 2 := by positivity
  have hD₂ : 0 ≤ 16*D/Real.log 2 := by positivity
  have hC₁ : 32*D ≤ C := by dsimp [C]; linarith
  have hC₂ : 48*D^2/Real.log 2 ≤ C := by dsimp [C]; linarith
  have hC₃ : 16*D/Real.log 2 ≤ C := by dsimp [C]; linarith
  refine ⟨hmass, fun ds hj => (hsquare ds (hj.trans (by decide))).1, ?_, ?_, ?_, ?_⟩
  · have hh := (hsquare [] (by simp)).2
    simp only [List.length_nil, latticeDiff] at hh
    have hbound : (∑' x, (w x * G x)^2) ≤ (8*D*(L:ℝ))^2 := by
      refine hh.trans ((mul_le_mul_of_nonneg_left (shellSum_square_zero N) (sq_nonneg D)).trans ?_)
      have hs : ((2:ℝ)^N)^2 ≤ (2*(L:ℝ))^2 := by gcongr
      nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 16*D^2 by positivity)]
    have hh' : Real.sqrt (∑' x, (w x * G x)^2) ≤ 8*D*L := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, hbound⟩
    exact hh'.trans (by gcongr; linarith)
  · intro j
    have hh := hsum [j] (by simp)
    simp only [List.length_cons, List.length_nil, zero_add] at hh
    calc
      _ ≤ D * (16*(2:ℝ)^N) :=
        hh.trans (mul_le_mul_of_nonneg_left (shellSum_mass_one N) hD.le)
      _ ≤ 32*D*L := by nlinarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 16*D by positivity)]
      _ ≤ _ := by gcongr
  · intro j
    have hh := (hsquare [j] (by simp)).2
    simp only [List.length_cons, List.length_nil, zero_add] at hh
    calc
      _ ≤ D^2 * (48*N) :=
        hh.trans (mul_le_mul_of_nonneg_left (shellSum_square_one N) (sq_nonneg D))
      _ ≤ (48*D^2/Real.log 2)*Real.log (2*L) := by
        calc
          _ ≤ D^2*(48*(Real.log (2*L)/Real.log 2)) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by gcongr
  · intro j k
    have hh := hsum [j,k] (by simp)
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hh
    calc
      _ ≤ D * (16*N) :=
        hh.trans (mul_le_mul_of_nonneg_left (shellSum_mass_two N) hD.le)
      _ ≤ (16*D/Real.log 2)*Real.log (2*L) := by
        calc
          _ ≤ D*(16*(Real.log (2*L)/Real.log 2)) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by gcongr

theorem CutMassiveGreen.proof_of (heat : CutHeatKernel.Stmt) : CutMassiveGreen.Stmt :=
  massiveGreen_of_pointwise (CutMassiveGreenPointwise.proof_of heat)

end SigmaModel
