import TimeCrossingBreakdown

/-!
# Module 3: Exact Discrete Heat-Kernel Localization, Algebraic Chernoff-Gaussian Tail Bounds,
#           and Quantitative Almost Reflection Positivity

Standalone zero-Mathlib Lean 4.36.0 formalization over an arbitrary linearly ordered field `K`:
1. Buffered positive-half-space support `BufferedPlus R f` (distance `>= R` from `H_-`) and
   exact finite-speed preservation of strict RP for `m < R` steps (`heatIterNeumann_finite_speed_strict_rp`),
   plus the repaired two-sided periodic-torus buffer theorem (`heatIterPeriodic_two_sided_strict_rp`).
2. Exact matrix-power representation `heatPowMatNeumann M tau m` of `G_tau^m`: symmetry,
   entrywise non-negativity, and `matVec (heatPowMatNeumann M tau m) f = heatIterNeumann tau m f`.
3. Universal algebraic Almost-RP lower bound from cross-plane `l2` leakage norm (zero square roots).
4. Exact finite-volume Neumann cosh-tilted superharmonic function `Phi_lam(x) = lam^d + lam^{-d}`
   (`d = 2M - 1 - x`) satisfying `(G_tau Phi_lam)(x) <= M(lam, tau) * Phi_lam(x)` at EVERY site
   including both reflecting boundaries, yielding the exact finite-volume Chernoff tail bound
     `sum_{i < M} P^m_{i, j} <= 2 * lam^{-R} * (1 + tau * (lam - 1)^2 / lam)^m`.
5. Quantitative Almost Reflection Positivity Theorem (Chernoff form, dyadic ballistic form `lam = 2`,
   and exact Gaussian-exponent dyadic decay `2^{-b}` whenever `R >= b * r`, `m <= b * s`,
   `18 * s * tau <= r^2`).
-/

namespace AlmostRPFlow

set_option linter.unusedSectionVars false

section BufferedSupportAndFiniteSpeed

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Observable `f` is supported at distance `>= R` from the negative half-space `H_- = {0, ..., M-1}`
    (i.e. `f(x) = 0` for all `x.val + 1 < M + R`). For `R = 1`, this is identically `InHalfSpacePlus f`. -/
def BufferedPlus {M : Nat} (R : Nat) (f : Fin (2 * M) → K) : Prop :=
  ∀ x : Fin (2 * M), x.val + 1 < M + R → f x = 0

theorem bufferedPlus_one_iff {M : Nat} (f : Fin (2 * M) → K) :
    BufferedPlus 1 f ↔ InHalfSpacePlus f := by
  constructor
  · intro h x hx; exact h x (by omega)
  · intro h x hx; exact h x (by omega)

theorem bufferedPlus_mono {M : Nat} {R₁ R₂ : Nat} (hR : R₁ ≤ R₂) {f : Fin (2 * M) → K}
    (hf : BufferedPlus R₂ f) : BufferedPlus R₁ f := by
  intro x hx; exact hf x (by omega)

/-- Theorem 3.1: One Neumann heat-kernel step reduces buffer distance by at most 1. -/
theorem heatStepNeumann_buffer_shift {M : Nat} (hM : 1 ≤ M) (tau : K) (R : Nat)
    {f : Fin (2 * M) → K} (hf : BufferedPlus (R + 1) f) :
    BufferedPlus R (heatStepNeumann tau f) := by
  intro x hx
  rw [heatStepNeumann_eval hM]
  split
  · rename_i h0
    have hlt0 : (⟨0, by omega⟩ : Fin (2 * M)).val + 1 < M + (R + 1) := by dsimp; omega
    have hlt1 : (⟨1, by omega⟩ : Fin (2 * M)).val + 1 < M + (R + 1) := by dsimp; omega
    rw [hf ⟨0, by omega⟩ hlt0, hf ⟨1, by omega⟩ hlt1]; grind
  · split
    · rename_i h0 hl
      have hltm : (⟨2 * M - 2, by omega⟩ : Fin (2 * M)).val + 1 < M + (R + 1) := by dsimp; omega
      have hltl : (⟨2 * M - 1, by omega⟩ : Fin (2 * M)).val + 1 < M + (R + 1) := by dsimp; omega
      rw [hf ⟨2 * M - 2, by omega⟩ hltm, hf ⟨2 * M - 1, by omega⟩ hltl]; grind
    · have hltm : (⟨x.val - 1, by omega⟩ : Fin (2 * M)).val + 1 < M + (R + 1) := by dsimp; omega
      have hltx : x.val + 1 < M + (R + 1) := by omega
      have hltp : (⟨x.val + 1, by omega⟩ : Fin (2 * M)).val + 1 < M + (R + 1) := by dsimp; omega
      rw [hf ⟨x.val - 1, by omega⟩ hltm, hf x hltx, hf ⟨x.val + 1, by omega⟩ hltp]; grind

theorem heatIterNeumann_buffer_shift {M : Nat} (hM : 1 ≤ M) (tau : K) (m R : Nat)
    {f : Fin (2 * M) → K} (hf : BufferedPlus (R + m) f) :
    BufferedPlus R (heatIterNeumann tau m f) := by
  induction m generalizing R with
  | zero => exact hf
  | succ k ih =>
    have hf' : BufferedPlus ((R + 1) + k) f := by
      intro x hx; exact hf x (by omega)
    have hstep := ih (R + 1) hf'
    exact heatStepNeumann_buffer_shift hM tau R hstep

/-- Theorem 3.2: Finite Speed of Discrete Propagation & Exact Preservation of Strict RP for `m < R`. -/
theorem heatIterNeumann_finite_speed_strict_rp {M : Nat} (hM : 1 ≤ M)
    {W : Fin (2 * M) → Fin (2 * M) → K} (hrp : IsReflectionPositive W)
    (tau : K) {m R : Nat} (hmR : m < R)
    {f : Fin (2 * M) → K} (hf : BufferedPlus R f) :
    InHalfSpacePlus (heatIterNeumann tau m f) ∧
    0 ≤ osForm W (heatIterNeumann tau m f) (heatIterNeumann tau m f) := by
  have hbuf : BufferedPlus (1 + m) f := bufferedPlus_mono (by omega) hf
  have h1 : BufferedPlus 1 (heatIterNeumann tau m f) :=
    heatIterNeumann_buffer_shift hM tau m 1 hbuf
  have hplus : InHalfSpacePlus (heatIterNeumann tau m f) := (bufferedPlus_one_iff _).mp h1
  exact ⟨hplus, hrp _ hplus⟩

/-- Iterated `m`-step periodic-torus heat-kernel flow `G_tau^{per, m}`. -/
def heatIterPeriodic {M : Nat} (tau : K) : Nat → (Fin (2 * M) → K) → (Fin (2 * M) → K)
  | 0, f => f
  | m + 1, f => heatStepPeriodic tau (heatIterPeriodic tau m f)

/-- Repaired Two-Sided Buffer on the Periodic Torus `Z_{2M}` (resolving Version 1 Defect E):
    `f` vanishes within distance `d` of BOTH the central plane `t = M - 1/2` AND the periodic
    wrap boundary `t = 2M - 1/2 ≡ -1/2`. -/
def TwoSidedBuffered {M : Nat} (d : Nat) (f : Fin (2 * M) → K) : Prop :=
  ∀ x : Fin (2 * M), (x.val < M + d ∨ 2 * M ≤ x.val + d) → f x = 0

/-- Theorem 3.3: Periodic-Torus Two-Sided Buffer Finite Speed & Strict RP Preservation (`m <= d`). -/
theorem heatStepPeriodic_two_sided_shift {M : Nat} (_hM : 2 ≤ M) (tau : K) (d : Nat)
    {f : Fin (2 * M) → K} (hf : TwoSidedBuffered (d + 1) f) :
    TwoSidedBuffered d (heatStepPeriodic tau f) := by
  intro x hx
  unfold heatStepPeriodic matVec
  rw [sumN_congr (g := fun _ => (0 : K))]
  · exact sumN_const_zero (2 * M)
  · intro j
    by_cases hfj : f j = 0
    · rw [hfj]; grind
    · have hj_in : M + (d + 1) ≤ j.val ∧ j.val + (d + 1) < 2 * M := by
        by_cases h1 : M + (d + 1) ≤ j.val ∧ j.val + (d + 1) < 2 * M
        · exact h1
        · exfalso
          have hor : j.val < M + (d + 1) ∨ 2 * M ≤ j.val + (d + 1) := by omega
          exact hfj (hf j hor)
      have hmat0 : heatMatPeriodic M tau x j = 0 := by
        unfold heatMatPeriodic
        have hneq : x ≠ j := by
          intro heq; subst heq; omega
        have hnadj : ¬((x.val + 1) % (2 * M) = j.val ∨ (j.val + 1) % (2 * M) = x.val) := by
          intro h
          rcases h with h1 | h2
          · by_cases hwrap : x.val + 1 < 2 * M
            · rw [Nat.mod_eq_of_lt hwrap] at h1; omega
            · have hxeq : x.val + 1 = 2 * M := by omega
              rw [hxeq, Nat.mod_self] at h1; omega
          · have hjlt : j.val + 1 < 2 * M := by omega
            rw [Nat.mod_eq_of_lt hjlt] at h2; omega
        simp [hneq, hnadj]
      rw [hmat0]; grind

theorem heatIterPeriodic_two_sided_strict_rp {M : Nat} (hM : 2 ≤ M)
    {W : Fin (2 * M) → Fin (2 * M) → K} (hrp : IsReflectionPositive W)
    (tau : K) {m d : Nat} (hmd : m ≤ d)
    {f : Fin (2 * M) → K} (hf : TwoSidedBuffered d f) :
    InHalfSpacePlus (heatIterPeriodic tau m f) ∧
    0 ≤ osForm W (heatIterPeriodic tau m f) (heatIterPeriodic tau m f) := by
  have hgen : ∀ (k r : Nat), TwoSidedBuffered (r + k) f → TwoSidedBuffered r (heatIterPeriodic tau k f) := by
    intro k
    induction k with
    | zero => intro r hr; exact hr
    | succ k ih =>
      intro r hr
      have hr' : TwoSidedBuffered ((r + 1) + k) f := by
        intro x hx; exact hr x (by omega)
      exact heatStepPeriodic_two_sided_shift hM tau r (ih (r + 1) hr')
  have h0 : TwoSidedBuffered 0 (heatIterPeriodic tau m f) := by
    apply hgen m 0
    intro x hx; apply hf x; omega
  have hplus : InHalfSpacePlus (heatIterPeriodic tau m f) := by
    intro x hx; exact h0 x (Or.inl (by omega))
  exact ⟨hplus, hrp _ hplus⟩

end BufferedSupportAndFiniteSpeed

/-! ## Section 2: Exact Matrix Powers & Algebraic Almost-RP from Leakage Norm -/

section MatrixPowersAndAlmostRP

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Square matrix multiplication on `Fin n`. -/
def matMul {n : Nat} (A B : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => sumN n (fun l => A i l * B l j)

theorem matVec_matMul {n : Nat} (A B : Fin n → Fin n → K) (f : Fin n → K) :
    matVec (matMul A B) f = matVec A (matVec B f) := by
  funext i
  unfold matVec matMul
  have h1 : sumN n (fun j => sumN n (fun l => A i l * B l j) * f j) =
            sumN n (fun j => sumN n (fun l => A i l * (B l j * f j))) := by
    apply sumN_congr; intro j
    rw [← sumN_mul_right]
    apply sumN_congr; intro l; grind
  rw [h1, sumN_swap]
  apply sumN_congr; intro l
  rw [sumN_mul_left]

/-- Exact `m`-step Neumann heat-kernel transition matrix `P^m`. -/
def heatPowMatNeumann (M : Nat) (tau : K) : Nat → Fin (2 * M) → Fin (2 * M) → K
  | 0 => ultralocalKernel M
  | m + 1 => matMul (heatMatNeumann M tau) (heatPowMatNeumann M tau m)

theorem heatPowMatNeumann_vec {M : Nat} (tau : K) (m : Nat) (f : Fin (2 * M) → K) :
    matVec (heatPowMatNeumann M tau m) f = heatIterNeumann tau m f := by
  induction m with
  | zero =>
    funext i
    unfold heatPowMatNeumann heatIterNeumann matVec ultralocalKernel
    have h1 : sumN (2 * M) (fun j => (if i = j then (1 : K) else 0) * f j) =
              sumN (2 * M) (fun j => if j = i then f i else 0) := by
      apply sumN_congr; intro j
      by_cases hij : i = j
      · subst hij; simp; grind
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]; grind
    rw [h1, sumN_delta]
  | succ k ih =>
    unfold heatPowMatNeumann heatIterNeumann heatStepNeumann
    rw [matVec_matMul, ih]

theorem heatPowMatNeumann_nonneg {M : Nat} {tau : K} (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    (m : Nat) (i j : Fin (2 * M)) : 0 ≤ heatPowMatNeumann M tau m i j := by
  induction m generalizing i j with
  | zero =>
    unfold heatPowMatNeumann ultralocalKernel
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    split <;> grind
  | succ k ih =>
    unfold heatPowMatNeumann matMul
    exact sumN_nonneg (fun l => mul_nonneg_K (heatMatNeumann_nonneg ht0 ht1 i l) (ih l j))

/-- Symmetry of `P^m` (proved via `A * B = B * A` induction). -/
theorem heatPowMatNeumann_comm_step {M : Nat} (tau : K) (m : Nat) :
    matMul (heatMatNeumann M tau) (heatPowMatNeumann M tau m) =
    matMul (heatPowMatNeumann M tau m) (heatMatNeumann M tau) := by
  induction m with
  | zero =>
    funext i j
    unfold heatPowMatNeumann matMul ultralocalKernel
    have hL : sumN (2 * M) (fun l => heatMatNeumann M tau i l * (if l = j then 1 else 0)) =
              heatMatNeumann M tau i j := by
      have h1 : sumN (2 * M) (fun l => heatMatNeumann M tau i l * (if l = j then 1 else 0)) =
                sumN (2 * M) (fun l => if l = j then heatMatNeumann M tau i j else 0) := by
        apply sumN_congr; intro l
        by_cases hlj : l = j
        · subst hlj; simp; grind
        · simp [hlj]; grind
      rw [h1, sumN_delta]
    have hR : sumN (2 * M) (fun l => (if i = l then 1 else 0) * heatMatNeumann M tau l j) =
              heatMatNeumann M tau i j := by
      have h1 : sumN (2 * M) (fun l => (if i = l then 1 else 0) * heatMatNeumann M tau l j) =
                sumN (2 * M) (fun l => if l = i then heatMatNeumann M tau i j else 0) := by
        apply sumN_congr; intro l
        by_cases hil : i = l
        · subst hil; simp; grind
        · have hli : l ≠ i := fun h => hil h.symm
          simp [hil, hli]; grind
      rw [h1, sumN_delta]
    rw [hL, hR]
  | succ k ih =>
    funext i j
    have hassoc : ∀ (A B C : Fin (2 * M) → Fin (2 * M) → K) (x y : Fin (2 * M)),
        matMul A (matMul B C) x y = matMul (matMul A B) C x y := by
      intro A B C x y
      unfold matMul
      have h1 : sumN (2 * M) (fun l => A x l * sumN (2 * M) (fun r => B l r * C r y)) =
                sumN (2 * M) (fun l => sumN (2 * M) (fun r => A x l * B l r * C r y)) := by
        apply sumN_congr; intro l; rw [← sumN_mul_left]
        apply sumN_congr; intro r; grind
      have h2 : sumN (2 * M) (fun r => sumN (2 * M) (fun l => A x l * B l r) * C r y) =
                sumN (2 * M) (fun r => sumN (2 * M) (fun l => A x l * B l r * C r y)) := by
        apply sumN_congr; intro r; rw [← sumN_mul_right]
      rw [h1, h2, sumN_swap]
    change matMul (heatMatNeumann M tau) (matMul (heatMatNeumann M tau) (heatPowMatNeumann M tau k)) i j =
           matMul (matMul (heatMatNeumann M tau) (heatPowMatNeumann M tau k)) (heatMatNeumann M tau) i j
    rw [← hassoc, ih]

theorem heatPowMatNeumann_symm {M : Nat} (tau : K) (m : Nat) :
    IsSymmetricKernel (heatPowMatNeumann M tau m) := by
  induction m with
  | zero => exact ultralocalKernel_symm M
  | succ k ih =>
    intro i j
    change matMul (heatMatNeumann M tau) (heatPowMatNeumann M tau k) i j =
           matMul (heatMatNeumann M tau) (heatPowMatNeumann M tau k) j i
    have hcomm := congrFun (congrFun (heatPowMatNeumann_comm_step tau k) j) i
    rw [hcomm]
    unfold matMul
    apply sumN_congr; intro l
    rw [ih j l, heatMatNeumann_symm M tau l i]; grind

/-- Purely algebraic lemma: if `x^2 <= y^2` and `0 <= y`, then `-y <= x`. -/
theorem neg_le_of_sq_le_sq {x y : K} (hy : 0 ≤ y) (hsq : x * x ≤ y * y) : -y ≤ x := by
  by_cases h : -y ≤ x
  · exact h
  · exfalso
    have hpos : 0 < (-x) - y := by grind
    have hsum : 0 < (-x) + y := by grind
    have hprod := mul_pos_K hpos hsum
    grind

/-- Theorem 3.4: Universal Algebraic Almost-RP Lower Bound from Cross-Plane `l2` Leakage Norm
    (zero square roots, valid over any linearly ordered field `K`). -/
theorem almost_rp_from_leakage_norm {M : Nat} {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W) (hrp : IsReflectionPositive W)
    {CW : K} (hCW : 0 ≤ CW)
    (hrowW : ∀ i, sumN (2 * M) (fun j => absK (W i j)) ≤ CW)
    (hcolW : ∀ j, sumN (2 * M) (fun i => absK (W i j)) ≤ CW)
    {f g : Fin (2 * M) → K} {eps : K} (heps : 0 ≤ eps)
    (hleak : sqNormN (projMinus g) ≤ eps * eps * sqNormN f)
    (hplus : sqNormN (projPlus g) ≤ sqNormN f) :
    -(2 * CW * eps * sqNormN f) ≤ osForm W g g := by
  have hlow := osForm_halfspace_lower_bound hsym hinv hrp g
  have hsq_cross :
      osForm W (projMinus g) (projPlus g) * osForm W (projMinus g) (projPlus g) ≤
      (CW * eps * sqNormN f) * (CW * eps * sqNormN f) := by
    rw [osForm_eq_inner_matVec]
    have hsb := schur_bilinear_sq_bound W (thetaAct (projMinus g)) (projPlus g) hCW hCW hrowW hcolW
    rw [sqNormN_thetaAct] at hsb
    have hCW2 : 0 ≤ CW * CW := mul_nonneg_K hCW hCW
    have h1 : (CW * CW) * sqNormN (projMinus g) * sqNormN (projPlus g) ≤
              (CW * CW) * (eps * eps * sqNormN f) * sqNormN (projPlus g) := by
      have ha := mul_le_mul_nonneg_left_K hleak hCW2
      exact mul_le_mul_nonneg_right_K ha (sqNormN_nonneg _)
    have h2 : (CW * CW) * (eps * eps * sqNormN f) * sqNormN (projPlus g) ≤
              (CW * CW) * (eps * eps * sqNormN f) * sqNormN f := by
      have hc := mul_nonneg_K hCW2 (mul_nonneg_K (mul_nonneg_K heps heps) (sqNormN_nonneg f))
      exact mul_le_mul_nonneg_left_K hplus hc
    grind
  have hy_nn : 0 ≤ CW * eps * sqNormN f :=
    mul_nonneg_K (mul_nonneg_K hCW heps) (sqNormN_nonneg f)
  have hneg := neg_le_of_sq_le_sq hy_nn hsq_cross
  grind

end MatrixPowersAndAlmostRP

/-! ## Section 3: Exact Finite-Volume Neumann Cosh-Tilting & Algebraic Chernoff-Gaussian Tail Bounds -/

section CoshTiltedChernoffAndGaussian

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem powK_one (n : Nat) : powK (1 : K) n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [powK_succ, ih]; grind

theorem powK_ge_one {a : K} (ha : 1 ≤ a) (n : Nat) : 1 ≤ powK a n := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h := powK_le_powK (by grind : (0 : K) ≤ 1) ha n
  rw [powK_one] at h
  exact h

theorem powK_mul_inv {a : K} (ha : a ≠ 0) (n : Nat) : powK a n * powK a⁻¹ n = 1 := by
  rw [← powK_mul_dist, Lean.Grind.Field.mul_inv_cancel ha, powK_one]

/-- Discrete lazy-walk moment generating factor `M(lam, tau) = 1 + tau * (lam + lam^{-1} - 2)`. -/
def mgfFactor (lam tau : K) : K :=
  1 + tau * (lam + lam⁻¹ - 2)

theorem mgfFactor_ge_one {lam tau : K} (hlam : 1 < lam) (ht0 : 0 ≤ tau) :
    1 ≤ mgfFactor lam tau := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hlam_pos : 0 < lam := by grind
  have hlam_ne : lam ≠ 0 := by grind
  have hinv_pos : 0 < lam⁻¹ := inv_pos_K hlam_pos
  have hinv_cancel : lam * lam⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hlam_ne
  have hdiff : lam + lam⁻¹ - 2 = (lam - 1) * (lam - 1) * lam⁻¹ := by
    calc lam + lam⁻¹ - 2
        = lam * 1 - 2 * 1 + lam⁻¹ := by grind
      _ = lam * (lam * lam⁻¹) - 2 * (lam * lam⁻¹) + lam⁻¹ := by rw [hinv_cancel]
      _ = (lam - 1) * (lam - 1) * lam⁻¹ := by grind
  have hnn : 0 ≤ lam + lam⁻¹ - 2 := by
    rw [hdiff]
    exact mul_nonneg_K (sq_nonneg_K (lam - 1)) (by grind)
  unfold mgfFactor
  have hm := mul_nonneg_K ht0 hnn
  grind

theorem mgfFactor_eq_sq_form {lam tau : K} (hlam : 1 < lam) :
    mgfFactor lam tau = 1 + tau * ((lam - 1) * (lam - 1) * lam⁻¹) := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hlam_ne : lam ≠ 0 := by grind
  have hinv_cancel : lam * lam⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hlam_ne
  unfold mgfFactor
  congr 1; congr 1
  calc lam + lam⁻¹ - 2
      = lam * 1 - 2 * 1 + lam⁻¹ := by grind
    _ = lam * (lam * lam⁻¹) - 2 * (lam * lam⁻¹) + lam⁻¹ := by rw [hinv_cancel]
    _ = (lam - 1) * (lam - 1) * lam⁻¹ := by grind

/-- Finite-volume Neumann-adapted cosh tilting function:
    `Phi_lam(x) = lam^{2M - 1 - x} + (lam^{-1})^{2M - 1 - x}`. -/
def coshTilt (M : Nat) (lam : K) (x : Fin (2 * M)) : K :=
  powK lam (2 * M - 1 - x.val) + powK lam⁻¹ (2 * M - 1 - x.val)

theorem coshTilt_nonneg {M : Nat} {lam : K} (hlam : 1 < lam) (x : Fin (2 * M)) :
    0 ≤ coshTilt M lam x := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hlp : 0 < lam := by grind
  have hli : 0 < lam⁻¹ := inv_pos_K hlp
  unfold coshTilt
  have h1 := powK_nonneg (by grind : 0 ≤ lam) (2 * M - 1 - x.val)
  have h2 := powK_nonneg (by grind : 0 ≤ lam⁻¹) (2 * M - 1 - x.val)
  grind

/-- Exact Theorem 3.5: Finite-Volume Neumann Superharmonic Eigen-Inequality for `coshTilt`.
    At EVERY lattice site `x ∈ Fin (2*M)` (interior, left boundary `0`, AND right boundary `2M-1`),
      `(G_tau coshTilt)(x) <= M(lam, tau) * coshTilt(x)`. -/
theorem heatStepNeumann_coshTilt_le {M : Nat} (hM : 1 ≤ M) {lam tau : K}
    (hlam : 1 < lam) (ht0 : 0 ≤ tau) (_ht1 : 2 * tau ≤ 1) (x : Fin (2 * M)) :
    heatStepNeumann tau (coshTilt M lam) x ≤ mgfFactor lam tau * coshTilt M lam x := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hlp : 0 < lam := by grind
  have hlne : lam ≠ 0 := by grind
  have hinv_cancel : lam * lam⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hlne
  have hli : 0 < lam⁻¹ := inv_pos_K hlp
  have hli_le1 : lam⁻¹ ≤ 1 := by
    have h1 := mul_le_mul_nonneg_right_K (by grind : (1 : K) ≤ lam) (by grind : 0 ≤ lam⁻¹)
    grind
  rw [heatStepNeumann_eval hM]
  split
  · -- Left boundary x = 0: coshTilt(1) <= coshTilt(0), so (1-tau)Phi(0) + tau Phi(1) <= Phi(0) <= M * Phi(0)
    rename_i h0
    have hx0 : x = ⟨0, by omega⟩ := Fin.ext h0
    have hmono : coshTilt M lam ⟨1, by omega⟩ ≤ coshTilt M lam ⟨0, by omega⟩ := by
      unfold coshTilt
      dsimp only
      let k : Nat := 2 * M - 2
      have hk1 : 2 * M - 1 - 0 = k + 1 := by omega
      have hk0 : 2 * M - 1 - 1 = k := by omega
      rw [hk1, hk0, powK_succ, powK_succ]
      -- Need: lam^k + lam^{-k} <= lam^k * lam + lam^{-k} * lam^{-1}
      -- <=> (lam - 1) * (lam^k - lam^{-(k+1)}) >= 0
      have hge1 : 1 ≤ powK lam k := powK_ge_one (by grind) k
      have hle1 : powK lam⁻¹ (k + 1) ≤ 1 := powK_le_one (by grind) hli_le1 (k + 1)
      have hprod : 0 ≤ (lam - 1) * (powK lam k - powK lam⁻¹ (k + 1)) :=
        mul_nonneg_K (by grind) (by grind)
      have hstep : lam * powK lam⁻¹ (k + 1) = powK lam⁻¹ k := by
        rw [powK_succ]
        calc lam * (powK lam⁻¹ k * lam⁻¹)
            = powK lam⁻¹ k * (lam * lam⁻¹) := by grind
          _ = powK lam⁻¹ k * 1 := by rw [hinv_cancel]
          _ = powK lam⁻¹ k := by grind
      have hstep' : powK lam⁻¹ (k + 1) = powK lam⁻¹ k * lam⁻¹ := rfl
      grind
    have hle_phi0 : (1 - tau) * coshTilt M lam ⟨0, by omega⟩ + tau * coshTilt M lam ⟨1, by omega⟩ ≤
                    coshTilt M lam ⟨0, by omega⟩ := by
      have h1 := mul_le_mul_nonneg_left_K hmono ht0
      grind
    have hMge := mgfFactor_ge_one hlam ht0
    have hphi_nn := coshTilt_nonneg (M := M) hlam ⟨0, by omega⟩
    have h2 := mul_le_mul_nonneg_right_K hMge hphi_nn
    rw [hx0]; grind
  · split
    · -- Right boundary x = 2*M - 1: Phi(2M-1) = 2, Phi(2M-2) = lam + lam^{-1}
      rename_i h0 hlast
      have hxl : x = ⟨2 * M - 1, by omega⟩ := Fin.ext hlast
      have hval_l : coshTilt M lam ⟨2 * M - 1, by omega⟩ = 2 := by
        unfold coshTilt; dsimp only
        have hz : 2 * M - 1 - (2 * M - 1) = 0 := by omega
        rw [hz]; simp [powK]; grind
      have hval_m : coshTilt M lam ⟨2 * M - 2, by omega⟩ = lam + lam⁻¹ := by
        unfold coshTilt; dsimp only
        have h1 : 2 * M - 1 - (2 * M - 2) = 1 := by omega
        rw [h1]; simp [powK]; grind
      have hcx : coshTilt M lam x = coshTilt M lam ⟨2 * M - 1, by omega⟩ :=
        congrArg (coshTilt M lam) hxl
      rw [hcx, hval_l, hval_m]
      have hMge := mgfFactor_ge_one hlam ht0
      unfold mgfFactor at hMge ⊢
      grind
    · -- Interior site 0 < x < 2*M - 1: EXACT eigenfunction equation!
      rename_i h0 hlast
      let k : Nat := 2 * M - 1 - (x.val + 1)
      have hkm : 2 * M - 1 - (x.val - 1) = k + 2 := by omega
      have hkx : 2 * M - 1 - x.val = k + 1 := by omega
      have hkp : 2 * M - 1 - (x.val + 1) = k := rfl
      have hEq :
          tau * coshTilt M lam ⟨x.val - 1, by omega⟩ +
          (1 - 2 * tau) * coshTilt M lam x +
          tau * coshTilt M lam ⟨x.val + 1, by omega⟩ =
          mgfFactor lam tau * coshTilt M lam x := by
        unfold coshTilt mgfFactor
        dsimp only
        rw [hkm, hkx, hkp]
        have hlam_p2 : powK lam (k + 2) = powK lam (k + 1) * lam := rfl
        have hlam_p1 : powK lam (k + 1) * lam⁻¹ = powK lam k := by
          rw [powK_succ]
          calc powK lam k * lam * lam⁻¹ = powK lam k * (lam * lam⁻¹) := by grind
            _ = powK lam k * 1 := by rw [hinv_cancel]
            _ = powK lam k := by grind
        have hinv_p2 : powK lam⁻¹ (k + 2) = powK lam⁻¹ (k + 1) * lam⁻¹ := rfl
        have hinv_p1 : powK lam⁻¹ (k + 1) * lam = powK lam⁻¹ k := by
          rw [powK_succ]
          calc powK lam⁻¹ k * lam⁻¹ * lam = powK lam⁻¹ k * (lam * lam⁻¹) := by grind
            _ = powK lam⁻¹ k * 1 := by rw [hinv_cancel]
            _ = powK lam⁻¹ k := by grind
        rw [hlam_p2, hinv_p2, ← hlam_p1, ← hinv_p1]
        grind
      rw [hEq]; exact le_refl_K _

/-- Theorem 3.6: Iterated `m`-Step Finite-Volume Cosh-Tilting Bound `(G_tau^m Phi_lam)(x) <= M(lam,tau)^m Phi_lam(x)`. -/
theorem heatIterNeumann_coshTilt_le {M : Nat} (hM : 1 ≤ M) {lam tau : K}
    (hlam : 1 < lam) (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1) (m : Nat) (x : Fin (2 * M)) :
    heatIterNeumann tau m (coshTilt M lam) x ≤ powK (mgfFactor lam tau) m * coshTilt M lam x := by
  induction m generalizing x with
  | zero => simp [heatIterNeumann, powK]; grind
  | succ k ih =>
    unfold heatIterNeumann heatStepNeumann matVec
    have h1 : sumN (2 * M) (fun j => heatMatNeumann M tau x j * heatIterNeumann tau k (coshTilt M lam) j) ≤
              sumN (2 * M) (fun j => heatMatNeumann M tau x j * (powK (mgfFactor lam tau) k * coshTilt M lam j)) := by
      apply sumN_le_sumN; intro j
      exact mul_le_mul_nonneg_left_K (ih j) (heatMatNeumann_nonneg ht0 ht1 x j)
    have h2 : sumN (2 * M) (fun j => heatMatNeumann M tau x j * (powK (mgfFactor lam tau) k * coshTilt M lam j)) =
              powK (mgfFactor lam tau) k * heatStepNeumann tau (coshTilt M lam) x := by
      unfold heatStepNeumann matVec
      rw [← sumN_mul_left]
      apply sumN_congr; intro j; grind
    have hMnn : 0 ≤ powK (mgfFactor lam tau) k := by
      have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      have hge := mgfFactor_ge_one hlam ht0
      exact powK_nonneg (by grind) k
    have h3 := mul_le_mul_nonneg_left_K (heatStepNeumann_coshTilt_le hM hlam ht0 ht1 x) hMnn
    rw [powK_succ]; grind

/-- Theorem 3.7: Exact Finite-Volume Chernoff Cross-Plane Mass Bound on the Neumann Heat Kernel `P^m`.
    For EVERY `M >= 1`, `m >= 0`, `R >= 1`, `lam > 1`, `0 <= tau <= 1/2`, and EVERY `j` with `M + R <= j + 1`:
      `sum_{i < M} P^m(i, j) <= 2 * (lam^{-1})^R * M(lam, tau)^m`. -/
theorem heatPowMatNeumann_cross_plane_chernoff {M : Nat} (hM : 1 ≤ M) {lam tau : K}
    (hlam : 1 < lam) (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    (m R : Nat) {j : Fin (2 * M)} (hj : M + R ≤ j.val + 1) :
    sumN (2 * M) (fun i => if i.val < M then heatPowMatNeumann M tau m i j else 0) ≤
    2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hlp : 0 < lam := by grind
  have hlne : lam ≠ 0 := by grind
  have hinv_cancel : lam * lam⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hlne
  have hli_pos : 0 < lam⁻¹ := inv_pos_K hlp
  have hli_le1 : lam⁻¹ ≤ 1 := by
    have h := mul_le_mul_nonneg_right_K (by grind : (1 : K) ≤ lam) (by grind : 0 ≤ lam⁻¹); grind
  have hlamM_pos : 0 < powK lam M := powK_pos hlp M
  -- Step 1: For every i < M, lam^M <= coshTilt(i)
  have hlow_i : ∀ i : Fin (2 * M), i.val < M → powK lam M ≤ coshTilt M lam i := by
    intro i hi
    unfold coshTilt
    have hge_pow : powK lam M ≤ powK lam (2 * M - 1 - i.val) := by
      have hexp : 2 * M - 1 - i.val = M + (M - 1 - i.val) := by omega
      rw [hexp, powK_add]
      have h1le : 1 ≤ powK lam (M - 1 - i.val) := powK_ge_one (by grind) (M - 1 - i.val)
      have hm := mul_le_mul_nonneg_left_K h1le (by grind : 0 ≤ powK lam M)
      grind
    have hnn := powK_nonneg (by grind : 0 ≤ lam⁻¹) (2 * M - 1 - i.val)
    grind
  -- Step 2: Multiply sum by lam^M and bound by (G_tau^m coshTilt)(j)
  have hchain :
      powK lam M * sumN (2 * M) (fun i => if i.val < M then heatPowMatNeumann M tau m i j else 0) ≤
      powK (mgfFactor lam tau) m * coshTilt M lam j := by
    rw [← sumN_mul_left]
    have h1 : sumN (2 * M) (fun i => powK lam M * (if i.val < M then heatPowMatNeumann M tau m i j else 0)) ≤
              sumN (2 * M) (fun i => heatPowMatNeumann M tau m j i * coshTilt M lam i) := by
      apply sumN_le_sumN; intro i
      rw [heatPowMatNeumann_symm tau m j i]
      by_cases hi : i.val < M
      · simp only [hi, ↓reduceIte]
        have hle := mul_le_mul_nonneg_right_K (hlow_i i hi) (heatPowMatNeumann_nonneg ht0 ht1 m i j)
        grind
      · simp only [hi, ↓reduceIte]
        have hnn := mul_nonneg_K (heatPowMatNeumann_nonneg ht0 ht1 m i j) (coshTilt_nonneg hlam i)
        grind
    have h2 : sumN (2 * M) (fun i => heatPowMatNeumann M tau m j i * coshTilt M lam i) =
              heatIterNeumann tau m (coshTilt M lam) j := by
      have hv := congrFun (heatPowMatNeumann_vec tau m (coshTilt M lam)) j
      exact hv
    have h3 := heatIterNeumann_coshTilt_le hM hlam ht0 ht1 m j
    grind
  -- Step 3: Upper-bound coshTilt(j) <= 2 * lam^M * (lam^{-1})^R
  have hhi_j : coshTilt M lam j ≤ 2 * powK lam M * powK lam⁻¹ R := by
    unfold coshTilt
    let d : Nat := 2 * M - 1 - j.val
    have hd_eq : 2 * M - 1 - j.val = d := rfl
    rw [hd_eq]
    have hd_le : d + R ≤ M := by omega
    have hinv_le_pos : powK lam⁻¹ d ≤ powK lam d := by
      have h1 := powK_le_one (by grind) hli_le1 d
      have h2 : 1 ≤ powK lam d := powK_ge_one (by grind) d
      grind
    have hpow_le : powK lam d ≤ powK lam M * powK lam⁻¹ R := by
      have hcancel : powK lam M * powK lam⁻¹ R = powK lam (M - R) := by
        have hMeq : powK lam M = powK lam (M - R) * powK lam R := by
          rw [← powK_add]; congr 1; omega
        have hpair : powK lam R * powK lam⁻¹ R = 1 := powK_mul_inv hlne R
        calc powK lam M * powK lam⁻¹ R
            = (powK lam (M - R) * powK lam R) * powK lam⁻¹ R := by rw [hMeq]
          _ = powK lam (M - R) * (powK lam R * powK lam⁻¹ R) := by grind
          _ = powK lam (M - R) * 1 := by rw [hpair]
          _ = powK lam (M - R) := by grind
      rw [hcancel]
      have hsub : M - R = d + (M - R - d) := by omega
      rw [hsub, powK_add]
      have h1le : 1 ≤ powK lam (M - R - d) := powK_ge_one (by grind) (M - R - d)
      have hm := mul_le_mul_nonneg_left_K h1le (powK_nonneg (by grind : 0 ≤ lam) d)
      grind
    grind
  -- Step 4: Divide both sides by lam^M > 0
  have hMge1 : 1 ≤ mgfFactor lam tau := mgfFactor_ge_one hlam ht0
  have hMnn : 0 ≤ powK (mgfFactor lam tau) m := powK_nonneg (by grind) m
  have hcomb :
      powK lam M * sumN (2 * M) (fun i => if i.val < M then heatPowMatNeumann M tau m i j else 0) ≤
      (2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m) * powK lam M := by
    have h1 := mul_le_mul_nonneg_left_K hhi_j hMnn
    grind
  have hdiv := div_le_of_le_mul_K hlamM_pos (by grind :
      sumN (2 * M) (fun i => if i.val < M then heatPowMatNeumann M tau m i j else 0) * powK lam M ≤
      (2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m) * powK lam M)
  have hlM_ne : powK lam M ≠ 0 := by grind
  have hlM_cancel : powK lam M * (powK lam M)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hlM_ne
  calc sumN (2 * M) (fun i => if i.val < M then heatPowMatNeumann M tau m i j else 0)
      = sumN (2 * M) (fun i => if i.val < M then heatPowMatNeumann M tau m i j else 0) *
        (powK lam M * (powK lam M)⁻¹) := by rw [hlM_cancel]; grind
    _ = sumN (2 * M) (fun i => if i.val < M then heatPowMatNeumann M tau m i j else 0) *
        powK lam M * (powK lam M)⁻¹ := by grind
    _ ≤ 2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m := hdiv

/-- Symmetric row-sum cross-plane Chernoff bound: for every `i < M`,
    `sum_{j >= M+R-1} P^m(i, j) <= 2 * (lam^{-1})^R * M(lam, tau)^m`. -/
theorem heatPowMatNeumann_row_cross_plane_chernoff {M : Nat} (hM : 1 ≤ M) {lam tau : K}
    (hlam : 1 < lam) (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    (m R : Nat) {i : Fin (2 * M)} (hi : i.val < M) :
    sumN (2 * M) (fun j => if M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0) ≤
    2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hlp : 0 < lam := by grind
  have hlne : lam ≠ 0 := by grind
  have hinv_cancel : lam * lam⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hlne
  have hli_pos : 0 < lam⁻¹ := inv_pos_K hlp
  have hli_le1 : lam⁻¹ ≤ 1 := by
    have h := mul_le_mul_nonneg_right_K (by grind : (1 : K) ≤ lam) (by grind : 0 ≤ lam⁻¹); grind
  let phiL : Fin (2 * M) → K := thetaAct (coshTilt M lam)
  have hphiL_iter : ∀ x : Fin (2 * M),
      heatIterNeumann tau m phiL x ≤ powK (mgfFactor lam tau) m * phiL x := by
    intro x
    have hcomm : ∀ k (g : Fin (2 * M) → K),
        heatIterNeumann tau k (thetaAct g) = thetaAct (heatIterNeumann tau k g) := by
      intro k g
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold heatIterNeumann
        rw [ih, heatStepNeumann_commutes_theta]
    dsimp only [phiL]
    rw [hcomm m (coshTilt M lam)]
    exact heatIterNeumann_coshTilt_le hM hlam ht0 ht1 m (linkReflect M x)
  have hphiL_eq : ∀ x : Fin (2 * M), phiL x = powK lam x.val + powK lam⁻¹ x.val := by
    intro x
    dsimp only [phiL, thetaAct, coshTilt, linkReflect]
    have hsub : 2 * M - 1 - (2 * M - 1 - x.val) = x.val := by omega
    rw [hsub]
  have hMge1 : 1 ≤ mgfFactor lam tau := mgfFactor_ge_one hlam ht0
  have hMpow_ge1 : 1 ≤ powK (mgfFactor lam tau) m := powK_ge_one hMge1 m
  have hMnn : 0 ≤ powK (mgfFactor lam tau) m := by grind
  by_cases hR0 : R = 0
  · subst hR0
    have hrow1 : sumN (2 * M) (fun j => heatPowMatNeumann M tau m i j) = 1 := by
      have hv := congrFun (heatPowMatNeumann_vec tau m (fun _ => (1 : K))) i
      have hconst1 : ∀ k, heatIterNeumann (M := M) tau k (fun _ : Fin (2 * M) => (1 : K)) =
                          fun _ : Fin (2 * M) => (1 : K) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          unfold heatIterNeumann; rw [ih]; funext y
          rw [heatStepNeumann_eval hM]
          split
          · grind
          · split <;> grind
      have hsum1 : sumN (2 * M) (fun j => heatPowMatNeumann M tau m i j) =
                   matVec (heatPowMatNeumann M tau m) (fun _ => (1 : K)) i := by
        unfold matVec; apply sumN_congr; intro j; grind
      rw [hsum1, hv, hconst1 m]
    have hle1 : sumN (2 * M) (fun j => if M + 0 ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0) ≤ 1 := by
      rw [← hrow1]
      apply sumN_le_sumN; intro j
      split
      · exact le_refl_K _
      · exact heatPowMatNeumann_nonneg ht0 ht1 m i j
    simp only [powK_zero]; grind
  · have hlamMR_pos : 0 < powK lam (M + R - 1) := powK_pos hlp (M + R - 1)
    have hlow_j : ∀ j : Fin (2 * M), M + R ≤ j.val + 1 → powK lam (M + R - 1) ≤ phiL j := by
      intro j hj
      rw [hphiL_eq j]
      have hge : powK lam (M + R - 1) ≤ powK lam j.val := by
        have hexp : j.val = (M + R - 1) + (j.val - (M + R - 1)) := by omega
        rw [hexp, powK_add]
        have h1le : 1 ≤ powK lam (j.val - (M + R - 1)) := powK_ge_one (by grind) (j.val - (M + R - 1))
        have hm := mul_le_mul_nonneg_left_K h1le (by grind : 0 ≤ powK lam (M + R - 1))
        grind
      have hnn := powK_nonneg (by grind : 0 ≤ lam⁻¹) j.val
      grind
    have hhi_i : phiL i ≤ 2 * powK lam (M - 1) := by
      rw [hphiL_eq i]
      have h1 : powK lam⁻¹ i.val ≤ powK lam i.val := by
        have ha := powK_le_one (by grind) hli_le1 i.val
        have hb : 1 ≤ powK lam i.val := powK_ge_one (by grind) i.val
        grind
      have h2 : powK lam i.val ≤ powK lam (M - 1) := by
        have hexp : M - 1 = i.val + (M - 1 - i.val) := by omega
        rw [hexp, powK_add]
        have h1le : 1 ≤ powK lam (M - 1 - i.val) := powK_ge_one (by grind) (M - 1 - i.val)
        have hm := mul_le_mul_nonneg_left_K h1le (powK_nonneg (by grind : 0 ≤ lam) i.val)
        grind
      grind
    have hchain :
        powK lam (M + R - 1) * sumN (2 * M) (fun j => if M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0) ≤
        powK (mgfFactor lam tau) m * phiL i := by
      rw [← sumN_mul_left]
      have h1 : sumN (2 * M) (fun j => powK lam (M + R - 1) * (if M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0)) ≤
                sumN (2 * M) (fun j => heatPowMatNeumann M tau m i j * phiL j) := by
        apply sumN_le_sumN; intro j
        by_cases hj : M + R ≤ j.val + 1
        · simp only [hj, ↓reduceIte]
          have hle := mul_le_mul_nonneg_right_K (hlow_j j hj) (heatPowMatNeumann_nonneg ht0 ht1 m i j)
          grind
        · simp only [hj, ↓reduceIte]
          have hnn := mul_nonneg_K (heatPowMatNeumann_nonneg ht0 ht1 m i j) (coshTilt_nonneg hlam (linkReflect M j))
          dsimp only [phiL, thetaAct]; grind
      have h2 : sumN (2 * M) (fun j => heatPowMatNeumann M tau m i j * phiL j) =
                heatIterNeumann tau m phiL i := congrFun (heatPowMatNeumann_vec tau m phiL) i
      have h3 := hphiL_iter i
      grind
    have hpow_rel : powK lam (M - 1) = powK lam (M + R - 1) * powK lam⁻¹ R := by
      have hexp : M + R - 1 = (M - 1) + R := by omega
      rw [hexp, powK_add]
      have hpair : powK lam R * powK lam⁻¹ R = 1 := powK_mul_inv hlne R
      calc powK lam (M - 1)
          = powK lam (M - 1) * 1 := by grind
        _ = powK lam (M - 1) * (powK lam R * powK lam⁻¹ R) := by rw [hpair]
        _ = powK lam (M - 1) * powK lam R * powK lam⁻¹ R := by grind
    have hcomb :
        sumN (2 * M) (fun j => if M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0) * powK lam (M + R - 1) ≤
        (2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m) * powK lam (M + R - 1) := by
      have h1 := mul_le_mul_nonneg_left_K hhi_i hMnn
      rw [hpow_rel] at h1
      grind
    have hdiv := div_le_of_le_mul_K hlamMR_pos hcomb
    have hlMR_ne : powK lam (M + R - 1) ≠ 0 := by grind
    have hlMR_cancel : powK lam (M + R - 1) * (powK lam (M + R - 1))⁻¹ = 1 :=
      Lean.Grind.Field.mul_inv_cancel hlMR_ne
    calc sumN (2 * M) (fun j => if M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0)
        = sumN (2 * M) (fun j => if M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0) *
          (powK lam (M + R - 1) * (powK lam (M + R - 1))⁻¹) := by rw [hlMR_cancel]; grind
      _ = sumN (2 * M) (fun j => if M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0) *
          powK lam (M + R - 1) * (powK lam (M + R - 1))⁻¹ := by grind
      _ ≤ 2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m := hdiv

/-- Theorem 3.8: Exact `l2` Cross-Plane Leakage Bound for `G_tau^m f` via Schur's Test + Cosh-Chernoff.
    If `f` is buffered at distance `R` (`BufferedPlus R f`), then for EVERY `lam > 1`:
      `||projMinus (G_tau^m f)||_2^2 <= (2 * lam^{-R} * M(lam, tau)^m)^2 * ||f||_2^2`. -/
theorem heatIterNeumann_leakage_l2_chernoff {M : Nat} (hM : 1 ≤ M) {lam tau : K}
    (hlam : 1 < lam) (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    (m R : Nat) {f : Fin (2 * M) → K} (hf : BufferedPlus R f) :
    let eps := 2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m
    sqNormN (projMinus (heatIterNeumann tau m f)) ≤ eps * eps * sqNormN f := by
  dsimp only
  let eps : K := 2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hlp : 0 < lam := by grind
  have hMge1 : 1 ≤ mgfFactor lam tau := mgfFactor_ge_one hlam ht0
  have heps_nn : 0 ≤ eps := by
    have h1 := powK_nonneg (inv_nonneg_K (by grind : 0 ≤ lam)) R
    have h2 := powK_nonneg (by grind : 0 ≤ mgfFactor lam tau) m
    have h3 := mul_nonneg_K (by grind : (0 : K) ≤ 2) h1
    exact mul_nonneg_K h3 h2
  -- Define the restricted cross-plane block matrix B_{i,j} = P^m_{i,j} if i < M and M+R <= j+1 else 0
  let B : Fin (2 * M) → Fin (2 * M) → K := fun i j =>
    if i.val < M ∧ M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0
  have hproj_eq : projMinus (heatIterNeumann tau m f) = matVec B f := by
    funext i
    rw [← heatPowMatNeumann_vec tau m f]
    unfold projMinus matVec
    by_cases hi : i.val < M
    · simp only [hi, ↓reduceIte]
      apply sumN_congr; intro j
      by_cases hj : M + R ≤ j.val + 1
      · simp [B, hi, hj]
      · have hlt : j.val + 1 < M + R := by omega
        rw [hf j hlt]; simp [B, hi, hj]; grind
    · simp only [hi, ↓reduceIte]
      rw [sumN_congr (g := fun _ => (0 : K))]
      · exact (sumN_const_zero (2 * M)).symm
      · intro j; simp [B, hi]; grind
  rw [hproj_eq]
  apply schur_test_l2 B f heps_nn heps_nn
  · intro i
    by_cases hi : i.val < M
    · have heq : sumN (2 * M) (fun j => absK (B i j)) =
                 sumN (2 * M) (fun j => if M + R ≤ j.val + 1 then heatPowMatNeumann M tau m i j else 0) := by
        apply sumN_congr; intro j
        dsimp only [B]
        by_cases hj : M + R ≤ j.val + 1
        · simp only [hi, hj, and_self, ↓reduceIte]
          exact absK_of_nonneg (heatPowMatNeumann_nonneg ht0 ht1 m i j)
        · simp only [hi, hj, and_false, ↓reduceIte]
          exact absK_of_nonneg (le_refl_K 0)
      rw [heq]
      exact heatPowMatNeumann_row_cross_plane_chernoff hM hlam ht0 ht1 m R hi
    · have hz : sumN (2 * M) (fun j => absK (B i j)) = 0 := by
        rw [sumN_congr (g := fun _ => (0 : K))]
        · exact sumN_const_zero (2 * M)
        · intro j; dsimp only [B]; simp only [hi, false_and, ↓reduceIte]
          exact absK_of_nonneg (le_refl_K 0)
      rw [hz]; exact heps_nn
  · intro j
    by_cases hj : M + R ≤ j.val + 1
    · have heq : sumN (2 * M) (fun i => absK (B i j)) =
                 sumN (2 * M) (fun i => if i.val < M then heatPowMatNeumann M tau m i j else 0) := by
        apply sumN_congr; intro i
        dsimp only [B]
        by_cases hi : i.val < M
        · simp only [hi, hj, and_self, ↓reduceIte]
          exact absK_of_nonneg (heatPowMatNeumann_nonneg ht0 ht1 m i j)
        · simp only [hi, hj, false_and, ↓reduceIte]
          exact absK_of_nonneg (le_refl_K 0)
      rw [heq]
      exact heatPowMatNeumann_cross_plane_chernoff hM hlam ht0 ht1 m R hj
    · have hz : sumN (2 * M) (fun i => absK (B i j)) = 0 := by
        rw [sumN_congr (g := fun _ => (0 : K))]
        · exact sumN_const_zero (2 * M)
        · intro i; dsimp only [B]; simp only [hj, and_false, ↓reduceIte]
          exact absK_of_nonneg (le_refl_K 0)
      rw [hz]; exact heps_nn

/-- Theorem 3.9 (Headline): Quantitative Almost Reflection Positivity via Discrete Chernoff Localization.
    For ANY symmetric Theta-invariant RP kernel `W` with Schur norm `<= CW`, ANY `m >= 0`, `R >= 0`,
    `0 <= tau <= 1/2`, ANY `f` buffered at distance `R` from the reflection plane, and ANY tilt `lam > 1`:
      `⟨Theta(G_tau^m f), W (G_tau^m f)⟩ >= -4 * CW * lam^{-R} * (1 + tau*(lam-1)^2/lam)^m * ||f||_2^2`. -/
theorem quantitative_almost_rp_chernoff {M : Nat} (hM : 1 ≤ M)
    {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W) (hrp : IsReflectionPositive W)
    {CW : K} (hCW : 0 ≤ CW)
    (hrowW : ∀ i, sumN (2 * M) (fun j => absK (W i j)) ≤ CW)
    (hcolW : ∀ j, sumN (2 * M) (fun i => absK (W i j)) ≤ CW)
    {lam tau : K} (hlam : 1 < lam) (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    (m R : Nat) {f : Fin (2 * M) → K} (hf : BufferedPlus R f) :
    -(4 * CW * powK lam⁻¹ R * powK (mgfFactor lam tau) m * sqNormN f) ≤
    osForm W (heatIterNeumann tau m f) (heatIterNeumann tau m f) := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hlp : 0 < lam := by grind
  let eps : K := 2 * powK lam⁻¹ R * powK (mgfFactor lam tau) m
  have hMge1 : 1 ≤ mgfFactor lam tau := mgfFactor_ge_one hlam ht0
  have heps_nn : 0 ≤ eps := by
    have h1 := powK_nonneg (inv_nonneg_K (by grind : 0 ≤ lam)) R
    have h2 := powK_nonneg (by grind : 0 ≤ mgfFactor lam tau) m
    exact mul_nonneg_K (mul_nonneg_K (by grind : (0 : K) ≤ 2) h1) h2
  have hleak := heatIterNeumann_leakage_l2_chernoff hM hlam ht0 ht1 m R hf
  have hplus : sqNormN (projPlus (heatIterNeumann tau m f)) ≤ sqNormN f := by
    have hle_tot : sqNormN (projPlus (heatIterNeumann tau m f)) ≤ sqNormN (heatIterNeumann tau m f) := by
      unfold sqNormN innerN
      apply sumN_le_sumN; intro x
      unfold projPlus
      split
      · exact le_refl_K _
      · have := sq_nonneg_K (heatIterNeumann tau m f x); grind
    have hcontr := heatIterNeumann_l2_contraction hM ht0 ht1 m f
    grind
  have hmain := almost_rp_from_leakage_norm hsym hinv hrp hCW hrowW hcolW heps_nn hleak hplus
  dsimp only [eps] at hmain
  grind

/-- Theorem 3.10: Explicit Dyadic Ballistic Tail Specialization (`lam = 2`):
    `⟨Theta(G_tau^m f), W (G_tau^m f)⟩ >= -4 * CW * (1/2)^R * (1 + tau/2)^m * ||f||_2^2`. -/
theorem quantitative_almost_rp_ballistic_lam2 {M : Nat} (hM : 1 ≤ M)
    {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W) (hrp : IsReflectionPositive W)
    {CW : K} (hCW : 0 ≤ CW)
    (hrowW : ∀ i, sumN (2 * M) (fun j => absK (W i j)) ≤ CW)
    (hcolW : ∀ j, sumN (2 * M) (fun i => absK (W i j)) ≤ CW)
    {tau : K} (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    (m R : Nat) {f : Fin (2 * M) → K} (hf : BufferedPlus R f) :
    -(4 * CW * powK (2 : K)⁻¹ R * powK (1 + tau * (2 : K)⁻¹) m * sqNormN f) ≤
    osForm W (heatIterNeumann tau m f) (heatIterNeumann tau m f) := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h2gt1 : (1 : K) < 2 := by grind
  have hmain := quantitative_almost_rp_chernoff hM hsym hinv hrp hCW hrowW hcolW h2gt1 ht0 ht1 m R hf
  have hmgf2 : mgfFactor (2 : K) tau = 1 + tau * (2 : K)⁻¹ := by
    unfold mgfFactor
    have hne : (2 : K) ≠ 0 := by grind
    grind
  rw [hmgf2] at hmain
  exact hmain

/-- Canonical embedding of `Nat` into any linearly ordered field `K`. -/
def natK : Nat → K
  | 0 => 0
  | n + 1 => natK n + 1

theorem natK_nonneg (n : Nat) : 0 ≤ natK (K := K) n := by
  induction n with
  | zero => exact le_refl_K 0
  | succ k ih =>
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    unfold natK; grind

theorem natK_ge_one {n : Nat} (hn : 1 ≤ n) : 1 ≤ natK (K := K) n := by
  cases n with
  | zero => omega
  | succ k =>
    have hnn := natK_nonneg (K := K) k
    unfold natK; grind

/-- Algebraic Bernoulli Inequality over any linearly ordered field `K`:
    for `u >= -1`, `1 + n * u <= (1 + u)^n`. -/
theorem bernoulli_ge {u : K} (hu : -1 ≤ u) (n : Nat) :
    1 + natK n * u ≤ powK (1 + u) n := by
  induction n with
  | zero => simp [powK, natK]; grind
  | succ k ih =>
    rw [powK_succ]
    have h1u : 0 ≤ 1 + u := by grind
    have hmul := mul_le_mul_nonneg_right_K ih h1u
    have hku2 : 0 ≤ natK k * (u * u) := mul_nonneg_K (natK_nonneg k) (sq_nonneg_K u)
    unfold natK
    grind

/-- Purely algebraic upper envelope `(1 + u)^s <= 2` whenever `0 <= u` and `2 * s * u <= 1`. -/
theorem powK_one_add_le_two {u : K} (hu : 0 ≤ u) (s : Nat) (hsu : 2 * natK s * u ≤ 1) :
    powK (1 + u) s ≤ 2 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  by_cases hs0 : s = 0
  · subst hs0; simp [powK]; grind
  · have hs_ge1 : (1 : K) ≤ natK s := natK_ge_one (by omega)
    have h1mu : -1 ≤ -u := by
      have h2u : 2 * u ≤ 2 * natK s * u := by
        have h1 := mul_le_mul_nonneg_left_K hs_ge1 (by grind : (0 : K) ≤ 2)
        have h2 := mul_le_mul_nonneg_right_K h1 hu
        grind
      grind
    have hbern := bernoulli_ge (u := -u) h1mu s
    have hprod_le1 : powK (1 + u) s * powK (1 - u) s ≤ 1 := by
      rw [← powK_mul_dist]
      have hsq : (1 + u) * (1 - u) = 1 - u * u := by grind
      rw [hsq]
      have hnn : 0 ≤ 1 - u * u := by
        have hu1 : u ≤ 1 := by grind
        have hu2 := mul_le_mul_nonneg_left_K hu1 hu
        grind
      have hle1 : 1 - u * u ≤ 1 := by
        have := sq_nonneg_K u; grind
      exact powK_le_one hnn hle1 s
    have h1msu : (1 : K) ≤ 2 * (1 - natK s * u) := by grind
    have hpow_nn : 0 ≤ powK (1 + u) s := powK_nonneg (by grind) s
    have hstep1 : (1 - natK s * u) * powK (1 + u) s ≤ powK (1 - u) s * powK (1 + u) s := by
      have hlow : 1 - natK s * u ≤ powK (1 - u) s := by
        have : 1 + (-u) = 1 - u := by grind
        rw [this] at hbern; grind
      exact mul_le_mul_nonneg_right_K hlow hpow_nn
    have hstep2 : (1 - natK s * u) * powK (1 + u) s ≤ 1 := by grind
    have hstep3 : powK (1 + u) s ≤ 2 * ((1 - natK s * u) * powK (1 + u) s) := by
      have h := mul_le_mul_nonneg_right_K h1msu hpow_nn; grind
    grind

/-- Theorem 3.11 (Headline): Exact Algebraic Gaussian-Exponent Dyadic Decay (`2^{-b}`!).
    For ANY block count `b >= 1`, spatial block `r >= 1`, step block `s >= 1`, with
      `b * r <= R`, `m <= b * s`, `0 <= tau <= 1/2`, and Gaussian-regime condition
      `18 * s * tau <= r^2` (implying `R^2 / (m * tau) >= 18 * b` when `m * tau > 0`):
    there exists an explicit rational tilt `lam = 1 + 3 / r > 1` such that
      `lam^{-R} * M(lam, tau)^m <= (1/2)^b`,
    and hence EVERY symmetric Theta-invariant RP kernel `W` satisfies the Gaussian Almost-RP bound:
      `⟨Theta(G_tau^m f), W (G_tau^m f)⟩ >= -4 * CW * (1/2)^b * ||f||_2^2`! -/
theorem quantitative_almost_rp_gaussian_dyadic {M : Nat} (hM : 1 ≤ M)
    {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W) (hrp : IsReflectionPositive W)
    {CW : K} (hCW : 0 ≤ CW)
    (hrowW : ∀ i, sumN (2 * M) (fun j => absK (W i j)) ≤ CW)
    (hcolW : ∀ j, sumN (2 * M) (fun i => absK (W i j)) ≤ CW)
    {tau : K} (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    {m R b r s : Nat} (hr : 1 ≤ r) (hR : b * r ≤ R) (hm : m ≤ b * s)
    (hgauss : 18 * natK s * tau ≤ natK r * natK r)
    {f : Fin (2 * M) → K} (hf : BufferedPlus R f) :
    -(4 * CW * powK (2 : K)⁻¹ b * sqNormN f) ≤
    osForm W (heatIterNeumann tau m f) (heatIterNeumann tau m f) := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hr_ge1 : (1 : K) ≤ natK r := natK_ge_one hr
  have hr_pos : (0 : K) < natK r := by grind
  have hr_ne : natK (K := K) r ≠ 0 := by grind
  have hr_inv_pos : 0 < (natK (K := K) r)⁻¹ := inv_pos_K hr_pos
  have hr_cancel : natK (K := K) r * (natK (K := K) r)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hr_ne
  let alpha : K := 3 * (natK r)⁻¹
  have halpha_pos : 0 < alpha := mul_pos_K (by grind : (0 : K) < 3) hr_inv_pos
  let lam : K := 1 + alpha
  have hlam : 1 < lam := by dsimp only [lam]; grind
  have hlam_pos : 0 < lam := by grind
  have hlam_ne : lam ≠ 0 := by grind
  have hlam_cancel : lam * lam⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hlam_ne
  have hli_le1 : lam⁻¹ ≤ 1 := by
    have h := mul_le_mul_nonneg_right_K (by grind : (1 : K) ≤ lam) (inv_nonneg_K (by grind : 0 ≤ lam)); grind
  have hMge1 : 1 ≤ mgfFactor lam tau := mgfFactor_ge_one hlam ht0
  have hM_nn : 0 ≤ mgfFactor lam tau := by grind
  have hden_block : (4 : K) ≤ powK lam r := by
    have hb := bernoulli_ge (u := alpha) (by grind) r
    have hra : natK (K := K) r * alpha = 3 := by
      dsimp only [alpha]
      calc natK (K := K) r * (3 * (natK (K := K) r)⁻¹)
          = 3 * (natK (K := K) r * (natK (K := K) r)⁻¹) := by grind
        _ = 3 * 1 := by rw [hr_cancel]
        _ = 3 := by grind
    dsimp only [lam]; rw [hra] at hb; grind
  have hinv_block : powK lam⁻¹ r ≤ (4 : K)⁻¹ := by
    have hpair : powK lam r * powK lam⁻¹ r = 1 := powK_mul_inv hlam_ne r
    have h4cancel : (4 : K) * (4 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
    have hli_nn : 0 ≤ powK lam⁻¹ r := powK_nonneg (inv_nonneg_K (by grind)) r
    have h1 := mul_le_mul_nonneg_right_K hden_block hli_nn
    rw [hpair] at h1
    have h2 := mul_le_mul_nonneg_right_K h1 (inv_nonneg_K (by grind : (0 : K) ≤ 4))
    grind
  -- Step 2: One-block numerator upper bound: M(lam, tau)^s <= 2
  have hnum_block : powK (mgfFactor lam tau) s ≤ 2 := by
    rw [mgfFactor_eq_sq_form hlam]
    let u : K := tau * ((lam - 1) * (lam - 1) * lam⁻¹)
    have hu_nn : 0 ≤ u := mul_nonneg_K ht0 (mul_nonneg_K (sq_nonneg_K _) (inv_nonneg_K (by grind)))
    have h2su : 2 * natK s * u ≤ 1 := by
      have hu_le : u ≤ tau * (alpha * alpha) := by
        dsimp only [u]
        have hlam1 : lam - 1 = alpha := by dsimp only [lam]; grind
        rw [hlam1]
        have h1 := mul_le_mul_nonneg_left_K hli_le1 (sq_nonneg_K alpha)
        have h2 := mul_le_mul_nonneg_left_K h1 ht0
        grind
      have hs_nn : (0 : K) ≤ natK s := natK_nonneg s
      have h1 := mul_le_mul_nonneg_left_K hu_le (mul_nonneg_K (by grind : (0 : K) ≤ 2) hs_nn)
      have h2 : 2 * natK s * (tau * (alpha * alpha)) =
                (18 * natK s * tau) * ((natK r)⁻¹ * (natK r)⁻¹) := by
        dsimp only [alpha]; grind
      have h3 : (18 * natK s * tau) * ((natK r)⁻¹ * (natK r)⁻¹) ≤
                (natK r * natK r) * ((natK r)⁻¹ * (natK r)⁻¹) :=
        mul_le_mul_nonneg_right_K hgauss (mul_nonneg_K (by grind) (by grind))
      have h4 : (natK (K := K) r * natK r) * ((natK r)⁻¹ * (natK r)⁻¹) = 1 := by
        calc (natK (K := K) r * natK r) * ((natK r)⁻¹ * (natK r)⁻¹)
            = (natK r * (natK r)⁻¹) * (natK r * (natK r)⁻¹) := by grind
          _ = 1 * 1 := by rw [hr_cancel]
          _ = 1 := by grind
      grind
    exact powK_one_add_le_two hu_nn s h2su
  -- Step 3: Combine b blocks: lam^{-R} * M^m <= lam^{-b*r} * M^{b*s} <= ((1/4)*2)^b = (1/2)^b!
  have htail_le : powK lam⁻¹ R * powK (mgfFactor lam tau) m ≤ powK (2 : K)⁻¹ b := by
    have hR_le : powK lam⁻¹ R ≤ powK (powK lam⁻¹ r) b := by
      have hsub : R = r * b + (R - r * b) := by
        have hmul_comm : b * r = r * b := Nat.mul_comm b r
        omega
      rw [hsub, powK_add, powK_mul_exp]
      have h1 := powK_le_one (inv_nonneg_K (by grind : 0 ≤ lam)) hli_le1 (R - r * b)
      have hnn := powK_nonneg (inv_nonneg_K (by grind : 0 ≤ lam)) (r * b)
      rw [powK_mul_exp] at hnn
      have hm1 := mul_le_mul_nonneg_left_K h1 hnn
      grind
    have hm_le : powK (mgfFactor lam tau) m ≤ powK (powK (mgfFactor lam tau) s) b := by
      have hsub : s * b = m + (s * b - m) := by
        have hmul_comm : b * s = s * b := Nat.mul_comm b s
        omega
      rw [← powK_mul_exp, hsub, powK_add]
      have h1le : 1 ≤ powK (mgfFactor lam tau) (s * b - m) := powK_ge_one hMge1 (s * b - m)
      have hnn := powK_nonneg hM_nn m
      have hm1 := mul_le_mul_nonneg_left_K h1le hnn
      grind
    have hprod_le : powK lam⁻¹ R * powK (mgfFactor lam tau) m ≤
                    powK (powK lam⁻¹ r * powK (mgfFactor lam tau) s) b := by
      rw [powK_mul_dist]
      have hnn2 := powK_nonneg hM_nn m
      have hnn3 : 0 ≤ powK (powK lam⁻¹ r) b := powK_nonneg (powK_nonneg (inv_nonneg_K (by grind)) r) b
      have ha := mul_le_mul_nonneg_right_K hR_le hnn2
      have hb := mul_le_mul_nonneg_left_K hm_le hnn3
      exact Std.IsPreorder.le_trans _ _ _ ha hb
    have hblock_half : powK lam⁻¹ r * powK (mgfFactor lam tau) s ≤ (2 : K)⁻¹ := by
      have hnn_b := powK_nonneg hM_nn s
      have ha := mul_le_mul_nonneg_right_K hinv_block hnn_b
      have hb := mul_le_mul_nonneg_left_K hnum_block (inv_nonneg_K (by grind : (0 : K) ≤ 4))
      have h2eq : (4 : K)⁻¹ * 2 = (2 : K)⁻¹ := by
        have h4c : (4 : K) * (4 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
        have h2c : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
        grind
      rw [h2eq] at hb
      exact Std.IsPreorder.le_trans _ _ _ ha hb
    have hblock_nn : 0 ≤ powK lam⁻¹ r * powK (mgfFactor lam tau) s :=
      mul_nonneg_K (powK_nonneg (inv_nonneg_K (by grind)) r) (powK_nonneg hM_nn s)
    have hpow_half := powK_le_powK hblock_nn hblock_half b
    exact Std.IsPreorder.le_trans _ _ _ hprod_le hpow_half
  have hchern := quantitative_almost_rp_chernoff hM hsym hinv hrp hCW hrowW hcolW hlam ht0 ht1 m R hf
  have hcoeff_nn : 0 ≤ 4 * CW * sqNormN f :=
    mul_nonneg_K (mul_nonneg_K (by grind : (0 : K) ≤ 4) hCW) (sqNormN_nonneg f)
  have hscaled := mul_le_mul_nonneg_left_K htail_le hcoeff_nn
  grind

end CoshTiltedChernoffAndGaussian

end AlmostRPFlow
