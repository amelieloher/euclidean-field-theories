module

public import YMFlow.M3.Proofs.Retained.LimP
public import YMFlow.M3.Proofs.Retained.CcV
public import YMFlow.M3.Proofs.Retained.TorF
public import YMFlow.M3.Proofs.Retained.JetF
public import YMFlow.M3.Statements.Frames
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Laplace.RQ19
public import YMFlow.Lib.Laplace.RY1
public import YMFlow.Lib.Critical.RY6
public import YMFlow.Lib.Critical.RAC2
public import YMFlow.Lib.Taylor.Taylor35

/-!
# x.retained, stage S1: the sequence of tori

`TD`: the data of Laplace's method on one torus with the coefficients `F_h` of x.reproduction. `CSeq.comp`: subsequences.
`exists_seq`: from l.criticalfield, x.laplaceradius and x.reproduction there is a critical family on the tori of side `m + 1` with the data `TD`
on every torus. `inv0`: the inverse of the second derivative at `V = 1` is the inverse at `t = 0` in the tree gauge.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace YMFlow.Lib.Haar
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The data of Laplace's method on one torus and the coefficients `F₀`, `F₁` near the flat field. -/
structure TD (H : HaarChart N) (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (ρ : ℝ) (Lc : ℕ+)
    (U : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (F : Fin 4 → Field (Torus Lc) (SU N) → ℝ) where
  θ : ContDiffBump (0 : Lie N)
  cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)
  R : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
  Kc : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
  r₀ : ℝ
  r₁ : ℝ
  ρ₀ : ℝ
  lam : ℝ
  r : ℝ
  T : TorL H K W θ cc R Kc r₀ r₁ ρ₀ lam ρ
  gB : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), extL K.b (K.fineSide Lc) (cc B) = fun e => logSU (U (expField B) e)
  zO : ∀ e, extL K.b (K.fineSide Lc) (cc 0) e ∈ Bg N ∧ ‖extL K.b (K.fineSide Lc) (cc 0) e‖ < H.r
  hr : 0 < r
  f0 : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r,
    F 0 (expField B) - F 0 (expField 0) = phiT K (W 0) Lc θ (cc B, B) - phiT K (W 0) Lc θ (cc 0, 0)
  f1 : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r,
    F 1 (expField B) - F 1 (expField 0) = oneT H K W Lc θ cc B - oneT H K W Lc θ cc 0

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

/-- A subsequence of a critical family. -/
theorem cseq_comp (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    CSeq K W0 r r' (Lc ∘ φ) UZ CZ LZ (fun m => UT (φ m)) c₁ C₁ C₂ where
  hL := h.hL.comp hφ
  r0 := h.r0
  r'0 := h.r'0
  log := h.log
  famZ := h.famZ
  famT m := h.famT (φ m)
  uniq m := h.uniq (φ m)
  c10 := h.c10
  bT n m := h.bT n (φ m)
  C20 := h.C20
  cmp := h.cmp

/-- **The inverse at `t = 0` in the tree gauge.** -/
theorem inv0 (hI : M2.Image.Stmt N ε K) (hf : M2.IsCritFamZ K W0 r r' UZ CZ LZ) (hr : 0 ≤ r) (hr' : 0 ≤ r') {X : Lie N} (hX : ‖X‖ = 1)
    (hu : ∃! U, IsCriticalZ K W0 r 1 U) : IsTreeInv0 K W0 X (CZ 1) := by
  have h1 := (hf 1 fun f => by rw [Pi.one_apply, absSU_one (hN1 K)]; exact hr').1
  have e1 : UZ 1 = 1 := hu.unique h1.1 (crit_one K hI W0 hr X hX)
  rw [e1] at h1
  have e2 : ∀ p p', hessCoefT K W0 X 0 p p' = critHessZ K W0 1 1 p p' := fun p p' => by
    unfold hessCoefT
    rw [Lib.Taylor.taylorCoeff_zero_eq, magField_zero, magTilde_zero]
  unfold IsTreeInv0
  simp only [e2]
  exact h1.2.2

/-- The sides of the tori. -/
def side (m : ℕ) : ℕ+ := Nat.succPNat m

theorem side_lim : Tendsto (fun m => (side m : ℕ)) atTop atTop := tendsto_add_atTop_nat 1

/-- **The sequence of tori.** -/
theorem exists_seq (hR : Reproduction.Stmt N ε K) (hCF : M2.CriticalField.Stmt N ε K) (hLR : M2.LaplaceRadius.Stmt N ε K)
    (hI : M2.Image.Stmt N ε K) (H : HaarChart N) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1) {ρ : ℝ} (O : LgOk N ρ)
    {W : Fin 3 → LocalAction N Fd.c Fd.Cj} (hW : W = fun h : Fin 3 => Fd.Winf ⟨h, h.2.trans_le (Nat.succ_le_succ hq)⟩) :
    ∃ (r r' : ℝ) (UZ : Field ℤ (SU N) → Field ℤ (SU N)) (CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ)
      (UT : ∀ m, Field (Torus (side m)) (SU N) → Field (Torus (fS K side m)) (SU N)) (c₁ C₁ C₂ : ℕ → ℝ)
      (F : ∀ m, Fin 4 → Field (Torus (side m)) (SU N) → ℝ), CSeq K (W 0) r r' side UZ CZ LZ UT c₁ C₁ C₂ ∧
      ulim UZ (fun ℓ => crd (magA1 X) ℓ) = uA (aT K.b X) ∧ IsTreeInv0 K (W 0) X (CZ 1) ∧ (∀ m, IsLaplaceCoeffs K W (side m) (F m)) ∧
      ∀ m, Nonempty (TD H K W ρ (side m) (UT m) (F m)) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hW0 : W 0 = Fd.Winf 0 := by rw [hW]; rfl
  obtain ⟨hF, -, -⟩ := hR q hq Fd
  choose F hF using fun m => hF (side m)
  obtain ⟨ε₀, hε₀, -, -, ⟨-, hchart⟩, -⟩ := hLR Fd.c Fd.Cj 0
  obtain ⟨c₀C, hc₀C, -, hCF⟩ := hCF.2 q (by omega) Fd
  obtain ⟨η, hη, hlog⟩ := expSU_logSU_of_absSU (N := N) hN
  obtain ⟨r, hr, hk⟩ : ∃ r : ℝ, 0 < r ∧ (r ≤ ε₀ ∧ r ≤ c₀C ∧ r ≤ η ∧ r ≤ H.r / 8 ∧ r ≤ K.δ₀ / 32) := by
    have h1 := H.r_pos
    have h2 := K.δ₀_pos
    refine ⟨min ε₀ (min c₀C (min η (min (H.r / 8) (K.δ₀ / 32)))), by positivity, ?_⟩
    simp only [← le_min_iff]; exact le_rfl
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  have hHr := H.r_pos
  have hδ := K.δ₀_pos
  obtain ⟨r', hr', hCF⟩ := hCF r hr k2
  obtain ⟨hB1, hB2, hB3⟩ := hCF r' hr' le_rfl
  rw [← hW0] at hB1 hB2 hB3
  obtain ⟨UZ, CZ, LZ, UT, c₁, C₁, C₂, h, -, hbZ, -⟩ := exists_family side_lim hr hr' (fun V hV => hlog V (hV.trans k3)) hB1 hB2
  obtain ⟨cH, hcH, hZ, -, hT, -⟩ := hB1
  have h1 : ∀ f : Link ℤ, absSU ((1 : Field ℤ (SU N)) f) ≤ r' := fun f => by rw [Pi.one_apply, absSU_one (hN1 K)]; exact hr'.le
  refine ⟨r, r', UZ, CZ, LZ, UT, c₁, C₁, C₂, F, h, ulim_A1 hr' h.famZ h.c10 hbZ hB3 hX, inv0 hI h.famZ hr.le hr'.le hX (hZ 1 h1).1,
    fun m => by rw [hW]; exact hF m, fun m => ?_⟩
  obtain ⟨hTV, hTsm⟩ := hT (side m) (K.fineSide (side m)) rfl
  obtain ⟨θ, cc, r₀, r₁, S, hθ, hsm⟩ := exists_lapSetup H K W (W 0) (side m) hr (by linarith) (by linarith) (η := η) hlog (by linarith) hr' hcH
    (fun V hV => (hTV V hV).1) (fun V hV => (hTV V hV).2.1) (fun V hV => (hTV V hV).2.2.2) hTsm
  obtain ⟨s, hs, -, hFs⟩ := torF H K W (side m) S hr (by linarith) (by linarith) hθ hsm
    (fun c' hc' hcc V hV => (hchart c' hc' (hcc.trans k1) V hV).exists) (by rw [hW]; exact hF m)
  have hg := cc_gB h H m (by positivity) S
  have z : extL K.b (K.fineSide (side m)) (cc 0) = 0 := hg.self_of_nhds.trans (h.gB_zero H m)
  have z' : ∀ e, extL K.b (K.fineSide (side m)) (cc 0) e = 0 := fun e => congrFun z e
  exact ⟨⟨θ, cc, _, _, r₀, r₁, _, cH, s, ⟨S, O, fun e => by rw [z', norm_zero]; exact O.pos, fun e => by rw [z', norm_zero]; exact θ.rIn_pos⟩, hg,
    fun e => by rw [z', norm_zero]; exact ⟨zero_mem_Bg, hHr⟩, hs, fun B hB => (hFs B hB).1, fun B hB => (hFs B hB).2⟩⟩

end YMFlow.M3.Proofs.Retained
