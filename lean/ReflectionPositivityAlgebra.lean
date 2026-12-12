/-!
# Module 1: Finite-Lattice Osterwalder-Schrader Reflection Positivity Algebra
#           & Exact Preservation under Purely Spatial Smearing

Standalone zero-Mathlib Lean 4.36.0 formalization over an arbitrary linearly ordered field `K`:
1. Ordered-field finite sums, absolute value, natural powers, Cauchy-Schwarz, and Schur test.
2. Link-plane reflection involution `Theta` on `Fin (2 * M)` and site-plane reflection on
   `Fin (2 * M + 1)`, with exact half-space reversal and sum invariance.
3. Exact OS reflection bilinear form, symmetry, cross-plane block characterization of RP,
   rank-r positive transfer-matrix RP, exact exponential propagator RP identity, ultralocal RP,
   OS Cauchy-Schwarz, OS null-space radical, and exact time-shift contraction.
4. Exact half-space splitting identity decomposing any flowed OS form into two non-negative
   half-space terms plus a single cross-plane interference term.
5. Exact preservation of strict reflection positivity under arbitrary (and iterated) purely
   spatial smearing operators on finite space-time cylinders.
-/

namespace AlmostRPFlow

set_option linter.unusedSectionVars false

section OrderedFieldFoundations

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem le_refl_K (a : K) : a ≤ a := by grind

theorem mul_nonneg_K {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : 0 < a := by grind
      have hb' : 0 < b := by grind
      have h : 0 * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha' hb'
      grind

theorem mul_pos_K {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h : 0 * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  grind

theorem mul_le_mul_nonneg_left_K {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := mul_nonneg_K hc (by grind)
  grind

theorem mul_le_mul_nonneg_right_K {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := mul_nonneg_K (by grind) hc
  grind

theorem sq_nonneg_K (a : K) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact mul_nonneg_K ha ha
  · have hna : 0 ≤ -a := by grind
    have h := mul_nonneg_K hna hna
    grind

theorem am_gm_K (a b : K) : 2 * (a * b) ≤ a * a + b * b := by
  have h := sq_nonneg_K (a - b)
  grind

theorem inv_pos_K {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  by_cases h : 0 < a⁻¹
  · exact h
  · have hle : a⁻¹ ≤ 0 := by grind
    have hmul : a * a⁻¹ ≤ a * 0 := mul_le_mul_nonneg_left_K hle (by grind)
    have hne : a ≠ 0 := by grind
    have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem inv_nonneg_K {a : K} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have hz : (0 : K)⁻¹ = 0 := Lean.Grind.Field.inv_zero
    grind
  · have hpos : 0 < a := by grind
    have hi := inv_pos_K hpos
    grind

theorem div_le_of_le_mul_K {a b c : K} (hc : 0 < c) (h : a ≤ b * c) : a * c⁻¹ ≤ b := by
  have hci : 0 < c⁻¹ := inv_pos_K hc
  have h1 : a * c⁻¹ ≤ (b * c) * c⁻¹ := mul_le_mul_nonneg_right_K h (by grind)
  have hne : c ≠ 0 := by grind
  have hcc : c * c⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
  grind

def powK (a : K) : Nat → K
  | 0 => 1
  | k + 1 => powK a k * a

theorem powK_zero (a : K) : powK a 0 = 1 := rfl

theorem powK_succ (a : K) (k : Nat) : powK a (k + 1) = powK a k * a := rfl

theorem powK_add (a : K) (m n : Nat) : powK a (m + n) = powK a m * powK a n := by
  induction n with
  | zero => simp [powK]; grind
  | succ n ih =>
    rw [Nat.add_succ, powK_succ, ih, powK_succ]
    grind

theorem powK_nonneg {a : K} (ha : 0 ≤ a) (n : Nat) : 0 ≤ powK a n := by
  induction n with
  | zero =>
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind [powK]
  | succ n ih =>
    rw [powK_succ]
    exact mul_nonneg_K ih ha

theorem powK_pos {a : K} (ha : 0 < a) (n : Nat) : 0 < powK a n := by
  induction n with
  | zero =>
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind [powK]
  | succ n ih =>
    rw [powK_succ]
    exact mul_pos_K ih ha

theorem powK_le_powK {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    powK a n ≤ powK b n := by
  induction n with
  | zero => exact le_refl_K 1
  | succ n ih =>
    rw [powK_succ, powK_succ]
    have h1 : powK a n * a ≤ powK b n * a := mul_le_mul_nonneg_right_K ih ha
    have h2 : powK b n * a ≤ powK b n * b :=
      mul_le_mul_nonneg_left_K hab (powK_nonneg (by grind) n)
    grind

theorem powK_le_one {a : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : Nat) : powK a n ≤ 1 := by
  have h1 : powK (1 : K) n = 1 := by
    induction n with
    | zero => rfl
    | succ k ih => rw [powK_succ, ih]; grind
  have h := powK_le_powK ha0 ha1 n
  grind

theorem powK_mul_dist (a b : K) (n : Nat) : powK (a * b) n = powK a n * powK b n := by
  induction n with
  | zero => simp [powK]; grind
  | succ k ih =>
    rw [powK_succ, powK_succ, powK_succ, ih]
    grind

theorem powK_mul_exp (a : K) (m n : Nat) : powK a (m * n) = powK (powK a m) n := by
  induction n with
  | zero => simp [powK]
  | succ k ih =>
    rw [Nat.mul_succ, powK_add, ih, powK_succ]

/-- Classical absolute value over any linearly ordered field `K`. -/
noncomputable def absK (a : K) : K :=
  @ite K (0 ≤ a) (Classical.propDecidable _) a (-a)

theorem absK_nonneg (a : K) : 0 ≤ absK a := by
  unfold absK; split <;> grind

theorem le_absK (a : K) : a ≤ absK a := by
  unfold absK; split <;> grind

theorem neg_le_absK (a : K) : -a ≤ absK a := by
  unfold absK; split <;> grind

theorem absK_neg (a : K) : absK (-a) = absK a := by
  unfold absK; split <;> split <;> grind

theorem absK_of_nonneg {a : K} (ha : 0 ≤ a) : absK a = a := by
  unfold absK; split <;> grind

theorem absK_of_nonpos {a : K} (ha : a ≤ 0) : absK a = -a := by
  unfold absK; split <;> grind

theorem absK_mul (a b : K) : absK (a * b) = absK a * absK b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [absK_of_nonneg ha, absK_of_nonneg hb, absK_of_nonneg (mul_nonneg_K ha hb)]
    · have hb' : b ≤ 0 := by grind
      have hnb : 0 ≤ -b := by grind
      have hab : a * b ≤ 0 := by
        have := mul_nonneg_K ha hnb; grind
      rw [absK_of_nonneg ha, absK_of_nonpos hb', absK_of_nonpos hab]; grind
  · have ha' : a ≤ 0 := by grind
    have hna : 0 ≤ -a := by grind
    by_cases hb : 0 ≤ b
    · have hab : a * b ≤ 0 := by
        have := mul_nonneg_K hna hb; grind
      rw [absK_of_nonpos ha', absK_of_nonneg hb, absK_of_nonpos hab]; grind
    · have hb' : b ≤ 0 := by grind
      have hnb : 0 ≤ -b := by grind
      have hab : 0 ≤ a * b := by
        have := mul_nonneg_K hna hnb; grind
      rw [absK_of_nonpos ha', absK_of_nonpos hb', absK_of_nonneg hab]; grind

theorem absK_add_le (a b : K) : absK (a + b) ≤ absK a + absK b := by
  have h1 := le_absK a
  have h2 := le_absK b
  have h3 := neg_le_absK a
  have h4 := neg_le_absK b
  unfold absK; split <;> grind

theorem absK_le_iff {a b : K} : absK a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold absK; split <;> grind

/-- Finite sum over `0, 1, ..., n - 1`. -/
def sumN : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => sumN n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumN_zero (f : Fin 0 → K) : sumN 0 f = 0 := rfl

theorem sumN_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumN_const_zero (n : Nat) : sumN n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumN, ih]; grind

theorem sumN_add {n : Nat} (f g : Fin n → K) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp [sumN]; grind
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumN_sub {n : Nat} (f g : Fin n → K) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => simp [sumN]; grind
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumN_neg {n : Nat} (f : Fin n → K) :
    sumN n (fun i => -f i) = -sumN n f := by
  induction n with
  | zero => simp [sumN]; grind
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumN_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]; grind
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumN_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp [sumN]; grind
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumN_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumN n f := by
  induction n with
  | zero => exact le_refl_K 0
  | succ k ih =>
    simp only [sumN]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem sumN_le_sumN {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact le_refl_K 0
  | succ k ih =>
    simp only [sumN]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    grind

theorem absK_sumN_le {n : Nat} (f : Fin n → K) :
    absK (sumN n f) ≤ sumN n (fun i => absK (f i)) := by
  induction n with
  | zero =>
    simp only [sumN]
    rw [absK_of_nonneg (le_refl_K 0)]
    exact le_refl_K 0
  | succ k ih =>
    simp only [sumN]
    have h1 := absK_add_le (sumN k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)
    have h2 := ih (fun i => f i.castSucc)
    grind

theorem sumN_swap {m n : Nat} (F : Fin m → Fin n → K) :
    sumN m (fun i => sumN n (fun j => F i j)) =
    sumN n (fun j => sumN m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumN]
    exact (sumN_const_zero n).symm
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i j => F i.castSucc j)]
    rw [← sumN_add]

theorem sumN_delta {n : Nat} (j : Fin n) (v : K) :
    sumN n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [sumN]
    by_cases hj : j.val = k
    · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
      subst hjeq
      have hzero : sumN k (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then v else 0) = 0 := by
        rw [sumN_congr (g := fun _ => (0 : K))]
        · exact sumN_const_zero k
        · intro i
          have hne : i.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq
            have : i.val = k := congrArg Fin.val heq
            omega
          simp [hne]
      rw [hzero]
      simp; grind
    · have hlt : j.val < k := by omega
      let j' : Fin k := ⟨j.val, hlt⟩
      have hjeq : j = j'.castSucc := Fin.ext rfl
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro heq
        have : k = j.val := congrArg Fin.val heq
        omega
      have hrec : sumN k (fun i : Fin k => if i.castSucc = j then v else 0) =
                  sumN k (fun i : Fin k => if i = j' then v else 0) := by
        apply sumN_congr
        intro i
        split
        · rename_i h1
          have h2 : i = j' := Fin.ext (congrArg (Fin.val (n := k + 1)) h1)
          split
          · rfl
          · exfalso; exact ‹¬i = j'› h2
        · rename_i h1
          split
          · rename_i h2; exfalso; subst h2; exact h1 hjeq.symm
          · rfl
      rw [hrec, ih j']
      split
      · exfalso; exact hne_last ‹_›
      · grind

theorem sumN_succ_head {n : Nat} (g : Fin (n + 1) → K) :
    sumN (n + 1) g = g ⟨0, Nat.zero_lt_succ n⟩ + sumN n (fun u => g u.succ) := by
  induction n with
  | zero => simp [sumN]; grind
  | succ m ihm =>
    have hstep : sumN (m + 2) g = sumN (m + 1) (fun i => g i.castSucc) + g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    rw [hstep, ihm (fun i => g i.castSucc)]
    have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
    have htail : sumN (m + 1) (fun u : Fin (m + 1) => g u.succ) =
                 sumN m (fun u : Fin m => g u.succ.castSucc) + g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
      have h1 : sumN (m + 1) (fun u : Fin (m + 1) => g u.succ) =
                sumN m (fun u : Fin m => g u.castSucc.succ) + g (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ := rfl
      rw [h1]
      rfl
    rw [h0, htail]; grind

/-- Reversal of index order preserves `sumN`. -/
theorem sumN_rev {n : Nat} (f : Fin n → K) :
    sumN n (fun i => f ⟨n - 1 - i.val, by omega⟩) = sumN n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumN_succ_head (fun i => f ⟨k + 1 - 1 - i.val, by omega⟩)]
    have hhead : f ⟨k + 1 - 1 - (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).val, by omega⟩ =
                 f ⟨k, Nat.lt_succ_self k⟩ := rfl
    have htail : sumN k (fun i => f ⟨k + 1 - 1 - i.succ.val, by omega⟩) =
                 sumN k (fun i => f i.castSucc) := by
      have h1 := ih (fun i => f i.castSucc)
      rw [← h1]
      apply sumN_congr
      intro i
      congr 1
      apply Fin.ext
      change k + 1 - 1 - (i.val + 1) = k - 1 - i.val
      omega
    rw [hhead, htail]
    have hdef : sumN (k + 1) f = sumN k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ := rfl
    rw [hdef]; grind

/-- Standard finite inner product and squared Euclidean norm over `K`. -/
def innerN {n : Nat} (f g : Fin n → K) : K :=
  sumN n (fun i => f i * g i)

def sqNormN {n : Nat} (f : Fin n → K) : K :=
  innerN f f

theorem sqNormN_nonneg {n : Nat} (f : Fin n → K) : 0 ≤ sqNormN f :=
  sumN_nonneg (fun i => sq_nonneg_K (f i))

theorem innerN_comm {n : Nat} (f g : Fin n → K) : innerN f g = innerN g f := by
  unfold innerN
  apply sumN_congr; intro i; grind

/-- Theorem 1.1: Exact Cauchy-Schwarz inequality over any linearly ordered field `K`. -/
theorem cauchy_schwarz_N {n : Nat} (f g : Fin n → K) :
    innerN f g * innerN f g ≤ sqNormN f * sqNormN g := by
  have hquad : ∀ t : K, 0 ≤ sumN n (fun i => (f i + t * g i) * (f i + t * g i)) := by
    intro t; exact sumN_nonneg (fun i => sq_nonneg_K _)
  have hexpand : ∀ t : K,
      sumN n (fun i => (f i + t * g i) * (f i + t * g i)) =
      sqNormN f + 2 * t * innerN f g + t * t * sqNormN g := by
    intro t
    have h1 : sumN n (fun i => (f i + t * g i) * (f i + t * g i)) =
              sumN n (fun i => f i * f i + (2 * t) * (f i * g i) + (t * t) * (g i * g i)) := by
      apply sumN_congr; intro i; grind
    rw [h1, sumN_add, sumN_add, sumN_mul_left, sumN_mul_left]
    unfold sqNormN innerN
    grind
  by_cases hg : sqNormN g = 0
  · have hzero : ∀ i : Fin n, g i = 0 := by
      intro i
      have hge : g i * g i ≤ sqNormN g := by
        unfold sqNormN innerN
        have hstep : g i * g i = sumN n (fun j => if j = i then g j * g j else 0) := by
          have := sumN_delta i (g i * g i)
          rw [← this]
          apply sumN_congr; intro j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hstep]
        apply sumN_le_sumN
        intro j
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]; exact le_refl_K _
        · simp [hji]; exact sq_nonneg_K (g j)
      have hsq0 : g i * g i ≤ 0 := by grind
      have hsq_ge : 0 ≤ g i * g i := sq_nonneg_K (g i)
      have hsq_eq : g i * g i = 0 := by grind
      by_cases hgi : g i = 0
      · exact hgi
      · have hpos : 0 < g i * g i := by
          by_cases hlt : 0 < g i
          · exact mul_pos_K hlt hlt
          · have hneg : 0 < -g i := by grind
            have hp := mul_pos_K hneg hneg
            grind
        grind
    have hfg : innerN f g = 0 := by
      unfold innerN
      rw [sumN_congr (g := fun _ => (0 : K))]
      · exact sumN_const_zero n
      · intro i; rw [hzero i]; grind
    rw [hfg, hg]; grind
  · have hg_pos : 0 < sqNormN g := by
      have hge := sqNormN_nonneg g; grind
    let t : K := -(innerN f g) * (sqNormN g)⁻¹
    have h0 := hquad t
    rw [hexpand t] at h0
    have hinv : sqNormN g * (sqNormN g)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hg
    have hmul : 0 ≤ sqNormN g * (sqNormN f + 2 * t * innerN f g + t * t * sqNormN g) :=
      mul_nonneg_K (by grind) h0
    have hsimp : sqNormN g * (sqNormN f + 2 * t * innerN f g + t * t * sqNormN g) =
                 sqNormN f * sqNormN g - innerN f g * innerN f g := by
      dsimp only [t]
      have hstep1 : sqNormN g * (-(innerN f g) * (sqNormN g)⁻¹) = -(innerN f g) := by
        calc sqNormN g * (-(innerN f g) * (sqNormN g)⁻¹)
            = -(innerN f g) * (sqNormN g * (sqNormN g)⁻¹) := by grind
          _ = -(innerN f g) * 1 := by rw [hinv]
          _ = -(innerN f g) := by grind
      have hstep2 : sqNormN g * (-(innerN f g) * (sqNormN g)⁻¹ * (-(innerN f g) * (sqNormN g)⁻¹) * sqNormN g) =
                    innerN f g * innerN f g := by
        calc sqNormN g * (-(innerN f g) * (sqNormN g)⁻¹ * (-(innerN f g) * (sqNormN g)⁻¹) * sqNormN g)
            = (innerN f g * innerN f g) * ((sqNormN g * (sqNormN g)⁻¹) * (sqNormN g * (sqNormN g)⁻¹)) := by grind
          _ = (innerN f g * innerN f g) * (1 * 1) := by rw [hinv]
          _ = innerN f g * innerN f g := by grind
      grind
    grind

/-- Matrix-vector product on `Fin m × Fin n`. -/
def matVec {m n : Nat} (A : Fin m → Fin n → K) (f : Fin n → K) : Fin m → K :=
  fun i => sumN n (fun j => A i j * f j)

/-- Theorem 1.2: Exact Algebraic Schur Test for finite matrices over any linearly ordered field `K`.
    If every row `l1`-sum is `<= r` and every column `l1`-sum is `<= c`, then
    `||A f||_2^2 <= r * c * ||f||_2^2`. -/
theorem schur_test_l2 {m n : Nat} (A : Fin m → Fin n → K) (f : Fin n → K)
    {r c : K} (hr : 0 ≤ r) (_hc : 0 ≤ c)
    (hrow : ∀ i, sumN n (fun j => absK (A i j)) ≤ r)
    (hcol : ∀ j, sumN m (fun i => absK (A i j)) ≤ c) :
    sqNormN (matVec A f) ≤ r * c * sqNormN f := by
  have hpoint : ∀ i : Fin m,
      matVec A f i * matVec A f i ≤
      r * sumN n (fun j => absK (A i j) * (f j * f j)) := by
    intro i
    have h1 : absK (matVec A f i) ≤ sumN n (fun j => absK (A i j) * absK (f j)) := by
      unfold matVec
      calc absK (sumN n (fun j => A i j * f j))
          ≤ sumN n (fun j => absK (A i j * f j)) := absK_sumN_le _
        _ = sumN n (fun j => absK (A i j) * absK (f j)) := by
            apply sumN_congr; intro j; exact absK_mul _ _
    have hsq_abs : matVec A f i * matVec A f i = absK (matVec A f i) * absK (matVec A f i) := by
      unfold absK; split <;> grind
    have hsum_nonneg : 0 ≤ sumN n (fun j => absK (A i j) * absK (f j)) :=
      sumN_nonneg (fun j => mul_nonneg_K (absK_nonneg _) (absK_nonneg _))
    have hsq_le : matVec A f i * matVec A f i ≤
        (sumN n (fun j => absK (A i j) * absK (f j))) *
        (sumN n (fun j => absK (A i j) * absK (f j))) := by
      rw [hsq_abs]
      have ha1 := mul_le_mul_nonneg_right_K h1 (absK_nonneg (matVec A f i))
      have ha2 := mul_le_mul_nonneg_left_K h1 hsum_nonneg
      grind
    have hwcs : (sumN n (fun j => absK (A i j) * absK (f j))) *
                (sumN n (fun j => absK (A i j) * absK (f j))) ≤
                (sumN n (fun j => absK (A i j))) *
                (sumN n (fun j => absK (A i j) * (f j * f j))) := by
      have hdouble :
          (sumN n (fun j => absK (A i j))) * (sumN n (fun j => absK (A i j) * (f j * f j))) -
          (sumN n (fun j => absK (A i j) * absK (f j))) * (sumN n (fun j => absK (A i j) * absK (f j))) =
          sumN n (fun j => sumN n (fun l =>
            absK (A i j) * absK (A i l) * (absK (f j) - absK (f l)) * (absK (f j) - absK (f l)))) * (2 : K)⁻¹ := by
        have hpos2 : (0 : K) < 2 := by
          have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
        have hne2 : (2 : K) ≠ 0 := by grind
        have hinv2 : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne2
        have hS : sumN n (fun j => sumN n (fun l =>
            absK (A i j) * absK (A i l) * (absK (f j) - absK (f l)) * (absK (f j) - absK (f l)))) =
            2 * ((sumN n (fun j => absK (A i j))) * (sumN n (fun j => absK (A i j) * (f j * f j))) -
                 (sumN n (fun j => absK (A i j) * absK (f j))) * (sumN n (fun j => absK (A i j) * absK (f j)))) := by
          have hexp : ∀ j l,
              absK (A i j) * absK (A i l) * (absK (f j) - absK (f l)) * (absK (f j) - absK (f l)) =
              (absK (A i j) * (f j * f j)) * absK (A i l) +
              absK (A i j) * (absK (A i l) * (f l * f l)) -
              2 * ((absK (A i j) * absK (f j)) * (absK (A i l) * absK (f l))) := by
            intro j l
            have hfj : absK (f j) * absK (f j) = f j * f j := by unfold absK; split <;> grind
            have hfl : absK (f l) * absK (f l) = f l * f l := by unfold absK; split <;> grind
            grind
          have hrew : sumN n (fun j => sumN n (fun l =>
              absK (A i j) * absK (A i l) * (absK (f j) - absK (f l)) * (absK (f j) - absK (f l)))) =
              sumN n (fun j => sumN n (fun l =>
                (absK (A i j) * (f j * f j)) * absK (A i l) +
                absK (A i j) * (absK (A i l) * (f l * f l)) -
                2 * ((absK (A i j) * absK (f j)) * (absK (A i l) * absK (f l))))) := by
            apply sumN_congr; intro j; apply sumN_congr; intro l; exact hexp j l
          rw [hrew]
          have hstep1 : ∀ j, sumN n (fun l =>
              (absK (A i j) * (f j * f j)) * absK (A i l) +
              absK (A i j) * (absK (A i l) * (f l * f l)) -
              2 * ((absK (A i j) * absK (f j)) * (absK (A i l) * absK (f l)))) =
              (absK (A i j) * (f j * f j)) * sumN n (fun l => absK (A i l)) +
              absK (A i j) * sumN n (fun l => absK (A i l) * (f l * f l)) -
              2 * ((absK (A i j) * absK (f j)) * sumN n (fun l => absK (A i l) * absK (f l))) := by
            intro j
            rw [sumN_sub, sumN_add, sumN_mul_left, sumN_mul_left]
            have h3 : sumN n (fun l => 2 * ((absK (A i j) * absK (f j)) * (absK (A i l) * absK (f l)))) =
                      2 * ((absK (A i j) * absK (f j)) * sumN n (fun l => absK (A i l) * absK (f l))) := by
              rw [sumN_mul_left, sumN_mul_left]
            rw [h3]
          rw [sumN_congr hstep1, sumN_sub, sumN_add, sumN_mul_right, sumN_mul_right,
              sumN_mul_left, sumN_mul_right]
          grind
        rw [hS]
        grind
      have hnonneg_sum : 0 ≤ sumN n (fun j => sumN n (fun l =>
          absK (A i j) * absK (A i l) * (absK (f j) - absK (f l)) * (absK (f j) - absK (f l)))) := by
        apply sumN_nonneg; intro j
        apply sumN_nonneg; intro l
        have h1' := mul_nonneg_K (absK_nonneg (A i j)) (absK_nonneg (A i l))
        have h2' := sq_nonneg_K (absK (f j) - absK (f l))
        have h3' := mul_nonneg_K h1' h2'
        grind
      have hpos2 : (0 : K) < 2 := by
        have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
      have hinv2_nn : 0 ≤ (2 : K)⁻¹ := inv_nonneg_K (by grind)
      have hd_nn := mul_nonneg_K hnonneg_sum hinv2_nn
      grind
    have hterm_nn : 0 ≤ sumN n (fun j => absK (A i j) * (f j * f j)) :=
      sumN_nonneg (fun j => mul_nonneg_K (absK_nonneg _) (sq_nonneg_K _))
    have hr_le := mul_le_mul_nonneg_right_K (hrow i) hterm_nn
    grind
  unfold sqNormN innerN
  calc sumN m (fun i => matVec A f i * matVec A f i)
      ≤ sumN m (fun i => r * sumN n (fun j => absK (A i j) * (f j * f j))) := sumN_le_sumN hpoint
    _ = r * sumN m (fun i => sumN n (fun j => absK (A i j) * (f j * f j))) := sumN_mul_left _ _
    _ = r * sumN n (fun j => sumN m (fun i => absK (A i j) * (f j * f j))) := by rw [sumN_swap]
    _ = r * sumN n (fun j => sumN m (fun i => absK (A i j)) * (f j * f j)) := by
          congr 1; apply sumN_congr; intro j; exact sumN_mul_right _ _
    _ ≤ r * sumN n (fun j => c * (f j * f j)) := by
          apply mul_le_mul_nonneg_left_K _ hr
          apply sumN_le_sumN; intro j
          exact mul_le_mul_nonneg_right_K (hcol j) (sq_nonneg_K _)
    _ = r * c * sumN n (fun j => f j * f j) := by
          rw [sumN_mul_left]; grind

/-- Corollary 1.3: Algebraic bilinear Schur bound `|⟨u, W v⟩|^2 <= (r * c) * ||u||_2^2 * ||v||_2^2`. -/
theorem schur_bilinear_sq_bound {m n : Nat} (W : Fin m → Fin n → K)
    (u : Fin m → K) (v : Fin n → K) {r c : K} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hrow : ∀ i, sumN n (fun j => absK (W i j)) ≤ r)
    (hcol : ∀ j, sumN m (fun i => absK (W i j)) ≤ c) :
    innerN u (matVec W v) * innerN u (matVec W v) ≤
    (r * c) * sqNormN u * sqNormN v := by
  have hcs := cauchy_schwarz_N u (matVec W v)
  have hschur := schur_test_l2 W v hr hc hrow hcol
  have hu := sqNormN_nonneg u
  have h1 := mul_le_mul_nonneg_left_K hschur hu
  grind

end OrderedFieldFoundations

/-! ## Section 2: Link-Plane and Site-Plane Reflection Involutions -/

section ReflectionInvolutions

/-- Link-plane Euclidean time reflection on a chain of `2 * M` sites:
    `Theta(t) = 2 * M - 1 - t`, separating negative half-space `t < M` from
    positive half-space `t >= M` with zero fixed sites. -/
def linkReflect (M : Nat) (x : Fin (2 * M)) : Fin (2 * M) :=
  ⟨2 * M - 1 - x.val, by omega⟩

/-- Site-plane Euclidean time reflection on `2 * M + 1` sites with fixed plane `t = M`. -/
def siteReflect (M : Nat) (x : Fin (2 * M + 1)) : Fin (2 * M + 1) :=
  ⟨2 * M - x.val, by omega⟩

/-- Theorem 1.4: Link-plane reflection `Theta` is an exact involution. -/
theorem linkReflect_invol (M : Nat) (x : Fin (2 * M)) :
    linkReflect M (linkReflect M x) = x := by
  apply Fin.ext
  simp only [linkReflect]
  omega

/-- Theorem 1.5: Site-plane reflection is an exact involution with unique fixed plane `t = M`. -/
theorem siteReflect_invol (M : Nat) (x : Fin (2 * M + 1)) :
    siteReflect M (siteReflect M x) = x := by
  apply Fin.ext
  simp only [siteReflect]
  omega

theorem siteReflect_fixed_iff (M : Nat) (x : Fin (2 * M + 1)) :
    siteReflect M x = x ↔ x.val = M := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [siteReflect] at hv
    omega
  · intro h
    apply Fin.ext
    simp only [siteReflect]
    omega

/-- Theorem 1.6: Link-plane reflection has no fixed sites and strictly swaps the two half-spaces. -/
theorem linkReflect_no_fixed (M : Nat) (x : Fin (2 * M)) :
    linkReflect M x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [linkReflect] at hv
  omega

theorem linkReflect_swaps_halfspace (M : Nat) (x : Fin (2 * M)) :
    (linkReflect M x).val < M ↔ M ≤ x.val := by
  simp only [linkReflect]
  omega

/-- Action of time reflection `Theta` on functions `Fin (2 * M) -> K`. -/
def thetaAct {K : Type} {M : Nat} (f : Fin (2 * M) → K) : Fin (2 * M) → K :=
  fun x => f (linkReflect M x)

theorem thetaAct_invol {K : Type} {M : Nat} (f : Fin (2 * M) → K) :
    thetaAct (thetaAct f) = f := by
  funext x
  simp only [thetaAct, linkReflect_invol]

/-- Positive half-space support predicate: `f` vanishes for all `t < M`. -/
def InHalfSpacePlus {K : Type} [Zero K] {M : Nat} (f : Fin (2 * M) → K) : Prop :=
  ∀ x : Fin (2 * M), x.val < M → f x = 0

/-- Negative half-space support predicate: `f` vanishes for all `t >= M`. -/
def InHalfSpaceMinus {K : Type} [Zero K] {M : Nat} (f : Fin (2 * M) → K) : Prop :=
  ∀ x : Fin (2 * M), M ≤ x.val → f x = 0

theorem thetaAct_maps_minus_to_plus {K : Type} [Zero K] {M : Nat} {f : Fin (2 * M) → K}
    (hf : InHalfSpaceMinus f) : InHalfSpacePlus (thetaAct f) := by
  intro x hx
  apply hf
  simp only [linkReflect]; omega

theorem thetaAct_maps_plus_to_minus {K : Type} [Zero K] {M : Nat} {f : Fin (2 * M) → K}
    (hf : InHalfSpacePlus f) : InHalfSpaceMinus (thetaAct f) := by
  intro x hx
  apply hf
  simp only [linkReflect]; omega

/-- Theorem 1.7: Reflection invariance of finite lattice sums and Euclidean norms. -/
theorem sumN_thetaAct {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
    {M : Nat} (f : Fin (2 * M) → K) :
    sumN (2 * M) (thetaAct f) = sumN (2 * M) f :=
  sumN_rev f

theorem sqNormN_thetaAct {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
    {M : Nat} (f : Fin (2 * M) → K) :
    sqNormN (thetaAct f) = sqNormN f :=
  sumN_rev (fun i => f i * f i)

end ReflectionInvolutions

/-! ## Section 3: Exact OS Reflection Positivity Algebra, Kernels & Half-Space Splitting -/

section ReflectionPositivityCore

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- The Osterwalder-Schrader reflection bilinear form `⟨Theta f, W g⟩`. -/
def osForm {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K)
    (f g : Fin (2 * M) → K) : K :=
  sumN (2 * M) (fun i => sumN (2 * M) (fun j => thetaAct f i * W i j * g j))

/-- Kernel symmetry `W(i, j) = W(j, i)`. -/
def IsSymmetricKernel {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K) : Prop :=
  ∀ i j, W i j = W j i

/-- Kernel reflection invariance `W(Theta i, Theta j) = W(i, j)`. -/
def IsThetaInvariant {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K) : Prop :=
  ∀ i j, W (linkReflect M i) (linkReflect M j) = W i j

/-- Strict Osterwalder-Schrader Reflection Positivity on `H_+`. -/
def IsReflectionPositive {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K) : Prop :=
  ∀ f : Fin (2 * M) → K, InHalfSpacePlus f → 0 ≤ osForm W f f

theorem osForm_eq_inner_matVec {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K)
    (f g : Fin (2 * M) → K) :
    osForm W f g = innerN (thetaAct f) (matVec W g) := by
  unfold osForm innerN matVec
  apply sumN_congr; intro i
  rw [← sumN_mul_left]
  apply sumN_congr; intro j; grind

/-- Theorem 1.8: Exact symmetry of the OS reflection form for symmetric Theta-invariant kernels. -/
theorem osForm_symm {M : Nat} {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W)
    (f g : Fin (2 * M) → K) :
    osForm W f g = osForm W g f := by
  unfold osForm
  have h1 : sumN (2 * M) (fun i => sumN (2 * M) (fun j => thetaAct f i * W i j * g j)) =
            sumN (2 * M) (fun i => sumN (2 * M) (fun j =>
              thetaAct f (linkReflect M i) * W (linkReflect M i) (linkReflect M j) * g (linkReflect M j))) := by
    rw [← sumN_thetaAct (fun i => sumN (2 * M) (fun j => thetaAct f i * W i j * g j))]
    apply sumN_congr; intro i
    dsimp only [thetaAct]
    rw [← sumN_thetaAct (fun j => f (linkReflect M (linkReflect M i)) * W (linkReflect M i) j * g j)]
    rfl
  rw [h1, sumN_swap]
  apply sumN_congr; intro j
  apply sumN_congr; intro i
  simp only [thetaAct, linkReflect_invol]
  rw [hinv i j, hsym i j]
  grind

theorem osForm_add_left {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K)
    (f₁ f₂ g : Fin (2 * M) → K) :
    osForm W (fun x => f₁ x + f₂ x) g = osForm W f₁ g + osForm W f₂ g := by
  unfold osForm
  rw [← sumN_add]
  apply sumN_congr; intro i
  rw [← sumN_add]
  apply sumN_congr; intro j
  simp only [thetaAct]; grind

theorem osForm_add_right {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K)
    (f g₁ g₂ : Fin (2 * M) → K) :
    osForm W f (fun x => g₁ x + g₂ x) = osForm W f g₁ + osForm W f g₂ := by
  unfold osForm
  rw [← sumN_add]
  apply sumN_congr; intro i
  rw [← sumN_add]
  apply sumN_congr; intro j; grind

theorem osForm_smul_left {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K)
    (c : K) (f g : Fin (2 * M) → K) :
    osForm W (fun x => c * f x) g = c * osForm W f g := by
  unfold osForm
  rw [← sumN_mul_left]
  apply sumN_congr; intro i
  rw [← sumN_mul_left]
  apply sumN_congr; intro j
  simp only [thetaAct]; grind

theorem osForm_smul_right {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K)
    (c : K) (f g : Fin (2 * M) → K) :
    osForm W f (fun x => c * g x) = c * osForm W f g := by
  unfold osForm
  rw [← sumN_mul_left]
  apply sumN_congr; intro i
  rw [← sumN_mul_left]
  apply sumN_congr; intro j; grind

/-- Theorem 1.9: Exact Reflection Invariance of the OS quadratic form `osForm W (Theta f) (Theta f) = osForm W f f`. -/
theorem osForm_thetaAct_self {M : Nat} {W : Fin (2 * M) → Fin (2 * M) → K}
    (hinv : IsThetaInvariant W) (f : Fin (2 * M) → K) :
    osForm W (thetaAct f) (thetaAct f) = osForm W f f := by
  unfold osForm
  rw [← sumN_thetaAct (fun i => sumN (2 * M) (fun j => thetaAct (thetaAct f) i * W i j * thetaAct f j))]
  apply sumN_congr; intro i
  dsimp only [thetaAct]
  rw [← sumN_thetaAct (fun j => f (linkReflect M (linkReflect M (linkReflect M i))) * W (linkReflect M i) j * f (linkReflect M j))]
  apply sumN_congr; intro j
  dsimp only [thetaAct]
  rw [linkReflect_invol, linkReflect_invol, hinv i j]

/-- Embedding of `Fin M` into the positive half-space `{M, ..., 2*M-1}`. -/
def posIdx (M : Nat) (u : Fin M) : Fin (2 * M) :=
  ⟨M + u.val, by omega⟩

/-- Exact sum decomposition of `Fin (2 * M)` into `H_-` and `H_+`. -/
theorem sumN_split_halfspace {M : Nat} (h : Fin (2 * M) → K) :
    sumN (2 * M) h =
    sumN M (fun u => h ⟨u.val, by omega⟩) + sumN M (fun u => h (posIdx M u)) := by
  have hgen : ∀ (a b : Nat) (g : Fin (a + b) → K),
      sumN (a + b) g =
      sumN a (fun u => g ⟨u.val, by omega⟩) + sumN b (fun u => g ⟨a + u.val, by omega⟩) := by
    intro a b
    induction b with
    | zero =>
      intro g
      simp only [Nat.add_zero, sumN]
      have hcongr : sumN a g = sumN a (fun u => g ⟨u.val, by omega⟩) := by
        apply sumN_congr; intro u; rfl
      rw [hcongr]; grind
    | succ k ih =>
      intro g
      have hstep : sumN (a + (k + 1)) g =
          sumN (a + k) (fun i => g i.castSucc) + g ⟨a + k, by omega⟩ := rfl
      rw [hstep, ih (fun i => g i.castSucc)]
      have h1 : sumN a (fun u : Fin a => g (⟨u.val, by omega⟩ : Fin (a + k)).castSucc) =
                sumN a (fun u : Fin a => g ⟨u.val, by omega⟩) := by
        apply sumN_congr; intro u; rfl
      have h2 : sumN k (fun u : Fin k => g (⟨a + u.val, by omega⟩ : Fin (a + k)).castSucc) +
                g ⟨a + k, by omega⟩ =
                sumN (k + 1) (fun u : Fin (k + 1) => g ⟨a + u.val, by omega⟩) := by
        have hdef : sumN (k + 1) (fun u : Fin (k + 1) => g ⟨a + u.val, by omega⟩) =
            sumN k (fun u : Fin k => g ⟨a + u.castSucc.val, by omega⟩) + g ⟨a + k, by omega⟩ := rfl
        rw [hdef]
        congr 1
      rw [h1, ← h2]
      grind
  have heq : 2 * M = M + M := by omega
  have hcast : ∀ (n₁ n₂ : Nat) (hn : n₁ = n₂) (g : Fin n₁ → K),
      sumN n₁ g = sumN n₂ (fun i => g ⟨i.val, by omega⟩) := by
    intro n₁ n₂ hn g
    subst hn
    apply sumN_congr; intro i; rfl
  rw [hcast (2 * M) (M + M) heq h, hgen M M]
  congr 1

/-- Theorem 1.10: Exact Cross-Plane Block Representation of `osForm W f g` for `f, g ∈ H_+`. -/
theorem osForm_halfspace_block_eq {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K)
    {f g : Fin (2 * M) → K} (hf : InHalfSpacePlus f) (hg : InHalfSpacePlus g) :
    osForm W f g =
    sumN M (fun u => sumN M (fun v =>
      f (posIdx M u) * W (linkReflect M (posIdx M u)) (posIdx M v) * g (posIdx M v))) := by
  unfold osForm
  rw [← sumN_thetaAct (fun i => sumN (2 * M) (fun j => thetaAct f i * W i j * g j))]
  rw [sumN_split_halfspace]
  dsimp only [thetaAct]
  have hleft : sumN M (fun u => sumN (2 * M) (fun j =>
      f (linkReflect M (linkReflect M ⟨u.val, by omega⟩)) * W (linkReflect M ⟨u.val, by omega⟩) j * g j)) = 0 := by
    rw [sumN_congr (g := fun _ => (0 : K))]
    · exact sumN_const_zero M
    · intro u
      rw [sumN_congr (g := fun _ => (0 : K))]
      · exact sumN_const_zero (2 * M)
      · intro j
        rw [linkReflect_invol, hf ⟨u.val, by omega⟩ u.isLt]; grind
  rw [hleft]
  have hright : sumN M (fun u => sumN (2 * M) (fun j =>
      f (linkReflect M (linkReflect M (posIdx M u))) * W (linkReflect M (posIdx M u)) j * g j)) =
      sumN M (fun u => sumN M (fun v =>
        f (posIdx M u) * W (linkReflect M (posIdx M u)) (posIdx M v) * g (posIdx M v))) := by
    apply sumN_congr; intro u
    rw [sumN_split_halfspace]
    have hlow : sumN M (fun v =>
        f (linkReflect M (linkReflect M (posIdx M u))) *
        W (linkReflect M (posIdx M u)) ⟨v.val, by omega⟩ * g ⟨v.val, by omega⟩) = 0 := by
      rw [sumN_congr (g := fun _ => (0 : K))]
      · exact sumN_const_zero M
      · intro v
        rw [hg ⟨v.val, by omega⟩ v.isLt]; grind
    rw [hlow]
    have hhi : sumN M (fun v =>
        f (linkReflect M (linkReflect M (posIdx M u))) *
        W (linkReflect M (posIdx M u)) (posIdx M v) * g (posIdx M v)) =
        sumN M (fun v =>
          f (posIdx M u) * W (linkReflect M (posIdx M u)) (posIdx M v) * g (posIdx M v)) := by
      apply sumN_congr; intro v
      rw [linkReflect_invol]
    rw [hhi]; grind
  rw [hright]; grind

/-- Theorem 1.11: Exact Algebraic Characterization of Strict RP via PSD of the Cross-Plane Block. -/
theorem osForm_rp_iff_cross_block_psd {M : Nat} (W : Fin (2 * M) → Fin (2 * M) → K) :
    IsReflectionPositive W ↔
    ∀ a : Fin M → K,
      0 ≤ sumN M (fun u => sumN M (fun v =>
        a u * W (linkReflect M (posIdx M u)) (posIdx M v) * a v)) := by
  constructor
  · intro hrp a
    let f : Fin (2 * M) → K := fun x =>
      if h : M ≤ x.val then a ⟨x.val - M, by omega⟩ else 0
    have hf : InHalfSpacePlus f := by
      intro x hx
      have hnot : ¬(M ≤ x.val) := by omega
      simp [f, hnot]
    have hpos := hrp f hf
    rw [osForm_halfspace_block_eq W hf hf] at hpos
    have hcongr : sumN M (fun u => sumN M (fun v =>
        f (posIdx M u) * W (linkReflect M (posIdx M u)) (posIdx M v) * f (posIdx M v))) =
        sumN M (fun u => sumN M (fun v =>
        a u * W (linkReflect M (posIdx M u)) (posIdx M v) * a v)) := by
      apply sumN_congr; intro u; apply sumN_congr; intro v
      have hfu : f (posIdx M u) = a u := by
        simp only [f, posIdx]
        have hm : M ≤ M + u.val := by omega
        simp only [hm, ↓reduceDIte]
        congr 1; apply Fin.ext; change M + u.val - M = u.val; omega
      have hfv : f (posIdx M v) = a v := by
        simp only [f, posIdx]
        have hm : M ≤ M + v.val := by omega
        simp only [hm, ↓reduceDIte]
        congr 1; apply Fin.ext; change M + v.val - M = v.val; omega
      rw [hfu, hfv]
    rw [hcongr] at hpos
    exact hpos
  · intro hpsd f hf
    rw [osForm_halfspace_block_eq W hf hf]
    exact hpsd (fun u => f (posIdx M u))

/-- Theorem 1.12: Positive Transfer-Matrix / Factorized Kernel RP Theorem.
    Any kernel whose cross-plane block admits a positive finite-rank factorization
    `W(Theta u, v) = sum_k lam_k * phi_k(u) * phi_k(v)` with `lam_k >= 0` is strictly RP. -/
theorem osForm_factorized_transfer_rp {M R : Nat} (W : Fin (2 * M) → Fin (2 * M) → K)
    (lam : Fin R → K) (phi : Fin R → Fin M → K)
    (hlam : ∀ k, 0 ≤ lam k)
    (hfac : ∀ u v : Fin M,
      W (linkReflect M (posIdx M u)) (posIdx M v) =
      sumN R (fun k => lam k * phi k u * phi k v)) :
    IsReflectionPositive W := by
  rw [osForm_rp_iff_cross_block_psd]
  intro a
  have hrew : sumN M (fun u => sumN M (fun v =>
      a u * W (linkReflect M (posIdx M u)) (posIdx M v) * a v)) =
      sumN R (fun k => lam k * (sumN M (fun u => a u * phi k u)) *
                               (sumN M (fun u => a u * phi k u))) := by
    have h1 : sumN M (fun u => sumN M (fun v =>
        a u * W (linkReflect M (posIdx M u)) (posIdx M v) * a v)) =
        sumN M (fun u => sumN M (fun v =>
          sumN R (fun k => lam k * (a u * phi k u) * (a v * phi k v)))) := by
      apply sumN_congr; intro u; apply sumN_congr; intro v
      rw [hfac u v, ← sumN_mul_left, ← sumN_mul_right]
      apply sumN_congr; intro k; grind
    rw [h1]
    have h2 : sumN M (fun u => sumN M (fun v =>
        sumN R (fun k => lam k * (a u * phi k u) * (a v * phi k v)))) =
        sumN M (fun u => sumN R (fun k =>
          sumN M (fun v => lam k * (a u * phi k u) * (a v * phi k v)))) := by
      apply sumN_congr; intro u; exact sumN_swap _
    rw [h2, sumN_swap]
    apply sumN_congr; intro k
    have h3 : sumN M (fun u => sumN M (fun v => lam k * (a u * phi k u) * (a v * phi k v))) =
              sumN M (fun u => (lam k * (a u * phi k u)) * sumN M (fun v => a v * phi k v)) := by
      apply sumN_congr; intro u; exact sumN_mul_left _ _
    rw [h3, sumN_mul_right, sumN_mul_left]
  rw [hrew]
  apply sumN_nonneg; intro k
  have hsq := sq_nonneg_K (sumN M (fun u => a u * phi k u))
  have hm := mul_nonneg_K (hlam k) hsq
  grind

/-- Exact integer distance `|x - y|` on `Nat`. -/
def natDist (x y : Nat) : Nat :=
  if x ≤ y then y - x else x - y

theorem natDist_symm (x y : Nat) : natDist x y = natDist y x := by
  unfold natDist; split <;> split <;> omega

theorem natDist_linkReflect (M : Nat) (x y : Fin (2 * M)) :
    natDist (linkReflect M x).val (linkReflect M y).val = natDist x.val y.val := by
  simp only [natDist, linkReflect]
  by_cases h1 : 2 * M - 1 - x.val ≤ 2 * M - 1 - y.val <;> by_cases h2 : x.val ≤ y.val <;>
    simp only [h1, h2, ↓reduceIte] <;> omega

/-- Massive 1D Euclidean lattice propagator `K_rho(x, y) = rho^{|x - y|}`. -/
def expKernel (M : Nat) (rho : K) (x y : Fin (2 * M)) : K :=
  powK rho (natDist x.val y.val)

theorem expKernel_symm (M : Nat) (rho : K) : IsSymmetricKernel (expKernel M rho) := by
  intro i j; unfold expKernel; rw [natDist_symm]

theorem expKernel_theta_inv (M : Nat) (rho : K) : IsThetaInvariant (expKernel M rho) := by
  intro i j; unfold expKernel; rw [natDist_linkReflect]

/-- Theorem 1.13: Exact Closed-Form Reflection Positivity of the Massive Lattice Propagator
    `K_rho(x, y) = rho^{|x - y|}` (`rho >= 0`):
    `⟨Theta f, K_rho f⟩ = rho * (sum_{u=0}^{M-1} rho^u * f(M+u))^2 >= 0`. -/
theorem expKernel_osForm_eq (M : Nat) (rho : K) {f : Fin (2 * M) → K}
    (hf : InHalfSpacePlus f) :
    osForm (expKernel M rho) f f =
    rho * (sumN M (fun u => powK rho u.val * f (posIdx M u))) *
          (sumN M (fun u => powK rho u.val * f (posIdx M u))) := by
  rw [osForm_halfspace_block_eq (expKernel M rho) hf hf]
  have hblock : ∀ u v : Fin M,
      expKernel M rho (linkReflect M (posIdx M u)) (posIdx M v) =
      rho * powK rho u.val * powK rho v.val := by
    intro u v
    unfold expKernel
    have hd : natDist (linkReflect M (posIdx M u)).val (posIdx M v).val = u.val + v.val + 1 := by
      simp only [natDist, linkReflect, posIdx]
      have hle : 2 * M - 1 - (M + u.val) ≤ M + v.val := by omega
      simp only [hle, ↓reduceIte]; omega
    rw [hd, powK_succ, powK_add]
    grind
  have h1 : sumN M (fun u => sumN M (fun v =>
      f (posIdx M u) * expKernel M rho (linkReflect M (posIdx M u)) (posIdx M v) * f (posIdx M v))) =
      sumN M (fun u => (rho * (powK rho u.val * f (posIdx M u))) *
        sumN M (fun v => powK rho v.val * f (posIdx M v))) := by
    apply sumN_congr; intro u
    rw [← sumN_mul_left]
    apply sumN_congr; intro v
    rw [hblock u v]; grind
  rw [h1, sumN_mul_right, sumN_mul_left]

theorem expKernel_strict_rp (M : Nat) {rho : K} (hrho : 0 ≤ rho) :
    IsReflectionPositive (expKernel M rho) := by
  intro f hf
  rw [expKernel_osForm_eq M rho hf]
  have hsq := sq_nonneg_K (sumN M (fun u => powK rho u.val * f (posIdx M u)))
  have hm := mul_nonneg_K hrho hsq
  grind

/-- Ultralocal / white-noise kernel `W_id(x, y) = delta_{x,y}`. -/
def ultralocalKernel (M : Nat) (x y : Fin (2 * M)) : K :=
  if x = y then 1 else 0

theorem ultralocalKernel_symm (M : Nat) : IsSymmetricKernel (ultralocalKernel M (K := K)) := by
  intro i j; unfold ultralocalKernel
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hc => h hc.symm
    simp [h, h']

theorem ultralocalKernel_theta_inv (M : Nat) : IsThetaInvariant (ultralocalKernel M (K := K)) := by
  intro i j; unfold ultralocalKernel
  have hiff : linkReflect M i = linkReflect M j ↔ i = j := by
    constructor
    · intro h
      have h' := congrArg (linkReflect M) h
      simpa [linkReflect_invol] using h'
    · intro h; rw [h]
  by_cases h : i = j
  · subst h; simp
  · have h' : linkReflect M i ≠ linkReflect M j := fun hc => h (hiff.mp hc)
    simp [h, h']

/-- Theorem 1.14: Exact Reflection Positivity (identically zero on `H_+`) of the ultralocal kernel. -/
theorem ultralocalKernel_strict_rp (M : Nat) :
    IsReflectionPositive (ultralocalKernel M (K := K)) := by
  intro f hf
  rw [osForm_halfspace_block_eq _ hf hf]
  have hz : sumN M (fun u => sumN M (fun v =>
      f (posIdx M u) * ultralocalKernel M (linkReflect M (posIdx M u)) (posIdx M v) * f (posIdx M v))) = 0 := by
    rw [sumN_congr (g := fun _ => (0 : K))]
    · exact sumN_const_zero M
    · intro u
      rw [sumN_congr (g := fun _ => (0 : K))]
      · exact sumN_const_zero M
      · intro v
        have hne : linkReflect M (posIdx M u) ≠ posIdx M v := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [linkReflect, posIdx] at hv
          omega
        simp [ultralocalKernel, hne]; grind
  rw [hz]; exact le_refl_K 0

/-- Theorem 1.15: Exact Osterwalder-Schrader Cauchy-Schwarz Inequality on `H_+`. -/
theorem os_cauchy_schwarz {M : Nat} {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W) (hrp : IsReflectionPositive W)
    {f g : Fin (2 * M) → K} (hf : InHalfSpacePlus f) (hg : InHalfSpacePlus g) :
    osForm W f g * osForm W f g ≤ osForm W f f * osForm W g g := by
  have hquad : ∀ t : K,
      0 ≤ osForm W f f + 2 * t * osForm W f g + t * t * osForm W g g := by
    intro t
    let h : Fin (2 * M) → K := fun x => f x + t * g x
    have hh : InHalfSpacePlus h := by
      intro x hx; simp only [h, hf x hx, hg x hx]; grind
    have hp := hrp h hh
    have hexp : osForm W h h =
        osForm W f f + 2 * t * osForm W f g + t * t * osForm W g g := by
      dsimp only [h]
      rw [osForm_add_left, osForm_add_right, osForm_add_right,
          osForm_smul_left, osForm_smul_right, osForm_smul_left, osForm_smul_right,
          osForm_symm hsym hinv g f]
      grind
    grind
  by_cases hgg : osForm W g g = 0
  · have hfg0 : osForm W f g = 0 := by
      by_cases hne : osForm W f g = 0
      · exact hne
      · have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
        have h2ne : (2 : K) * osForm W f g ≠ 0 := by
          intro hz
          have h2 : (2 : K) ≠ 0 := by grind
          have hi : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h2
          have : osForm W f g = 0 := by
            calc osForm W f g = ((2 : K)⁻¹ * (2 : K)) * osForm W f g := by grind
              _ = (2 : K)⁻¹ * ((2 : K) * osForm W f g) := by grind
              _ = (2 : K)⁻¹ * 0 := by rw [hz]
              _ = 0 := by grind
          exact hne this
        let t : K := -(osForm W f f + 1) * (2 * osForm W f g)⁻¹
        have ht := hquad t
        rw [hgg] at ht
        have hinv2 : (2 * osForm W f g) * (2 * osForm W f g)⁻¹ = 1 :=
          Lean.Grind.Field.mul_inv_cancel h2ne
        have hval : 2 * t * osForm W f g = -(osForm W f f + 1) := by
          dsimp only [t]
          calc 2 * (-(osForm W f f + 1) * (2 * osForm W f g)⁻¹) * osForm W f g
              = -(osForm W f f + 1) * ((2 * osForm W f g) * (2 * osForm W f g)⁻¹) := by grind
            _ = -(osForm W f f + 1) * 1 := by rw [hinv2]
            _ = -(osForm W f f + 1) := by grind
        grind
    rw [hfg0, hgg]; grind
  · have hgg_pos : 0 < osForm W g g := by
      have hnn := hrp g hg; grind
    let t : K := -(osForm W f g) * (osForm W g g)⁻¹
    have ht := hquad t
    have hinv_g : osForm W g g * (osForm W g g)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hgg
    have hmul := mul_nonneg_K (by grind : 0 ≤ osForm W g g) ht
    have hsimp : osForm W g g * (osForm W f f + 2 * t * osForm W f g + t * t * osForm W g g) =
                 osForm W f f * osForm W g g - osForm W f g * osForm W f g := by
      dsimp only [t]
      have hs1 : osForm W g g * (-(osForm W f g) * (osForm W g g)⁻¹) = -(osForm W f g) := by
        calc osForm W g g * (-(osForm W f g) * (osForm W g g)⁻¹)
            = -(osForm W f g) * (osForm W g g * (osForm W g g)⁻¹) := by grind
          _ = -(osForm W f g) * 1 := by rw [hinv_g]
          _ = -(osForm W f g) := by grind
      have hs2 : osForm W g g * (-(osForm W f g) * (osForm W g g)⁻¹ *
                 (-(osForm W f g) * (osForm W g g)⁻¹) * osForm W g g) =
                 osForm W f g * osForm W f g := by
        calc osForm W g g * (-(osForm W f g) * (osForm W g g)⁻¹ *
             (-(osForm W f g) * (osForm W g g)⁻¹) * osForm W g g)
            = (osForm W f g * osForm W f g) *
              ((osForm W g g * (osForm W g g)⁻¹) * (osForm W g g * (osForm W g g)⁻¹)) := by grind
          _ = (osForm W f g * osForm W f g) * (1 * 1) := by rw [hinv_g]
          _ = osForm W f g * osForm W f g := by grind
      grind
    grind

/-- Theorem 1.16: OS Null-Space Ideal / Radical Property (`⟨f, f⟩_Theta = 0 -> ⟨f, g⟩_Theta = 0`). -/
theorem os_null_space_ideal {M : Nat} {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W) (hrp : IsReflectionPositive W)
    {f g : Fin (2 * M) → K} (hf : InHalfSpacePlus f) (hg : InHalfSpacePlus g)
    (hnull : osForm W f f = 0) :
    osForm W f g = 0 := by
  have hcs := os_cauchy_schwarz hsym hinv hrp hf hg
  rw [hnull] at hcs
  have hsq := sq_nonneg_K (osForm W f g)
  have h0 : osForm W f g * osForm W f g = 0 := by grind
  by_cases h : osForm W f g = 0
  · exact h
  · have hpos : 0 < osForm W f g * osForm W f g := by
      by_cases hlt : 0 < osForm W f g
      · exact mul_pos_K hlt hlt
      · have hneg : 0 < -osForm W f g := by grind
        have hp := mul_pos_K hneg hneg
        grind
    grind

/-- Positive-time inward shift operator on `H_+` (shifts `t -> t + 1`, zero on boundary). -/
def timeShiftPlus {M : Nat} (f : Fin (2 * M) → K) : Fin (2 * M) → K :=
  fun x => if h : M < x.val then f ⟨x.val - 1, by omega⟩ else 0

theorem timeShiftPlus_in_halfspace {M : Nat} (f : Fin (2 * M) → K) :
    InHalfSpacePlus (timeShiftPlus f) := by
  intro x hx
  have hnot : ¬(M < x.val) := by omega
  simp [timeShiftPlus, hnot]

/-- Theorem 1.17: Exact Euclidean Time-Shift Contraction for `K_rho` (`0 <= rho <= 1`).
    If `f` vanishes on the outermost site `2*M-1`, then `timeShiftPlus` contracts the OS
    quadratic form by the exact transfer-matrix mass-gap factor `rho^2 <= 1`. -/
theorem expKernel_timeShift_contraction {M : Nat} {rho : K}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    {f : Fin (2 * M) → K} (hf : InHalfSpacePlus f)
    (hbdry : ∀ hM : 0 < M, f ⟨2 * M - 1, by omega⟩ = 0) :
    osForm (expKernel M rho) (timeShiftPlus f) (timeShiftPlus f) =
      rho * rho * osForm (expKernel M rho) f f ∧
    osForm (expKernel M rho) (timeShiftPlus f) (timeShiftPlus f) ≤
      osForm (expKernel M rho) f f := by
  have hshift_eq :
      sumN M (fun u => powK rho u.val * timeShiftPlus f (posIdx M u)) =
      rho * sumN M (fun u => powK rho u.val * f (posIdx M u)) := by
    cases M with
    | zero => simp [sumN]; grind
    | succ k =>
      rw [sumN_succ_head (fun u => powK rho u.val * timeShiftPlus f (posIdx (k + 1) u))]
      have h0 : timeShiftPlus f (posIdx (k + 1) ⟨0, Nat.zero_lt_succ k⟩) = 0 := by
        simp only [timeShiftPlus, posIdx]
        have hnot : ¬(k + 1 < k + 1 + 0) := by omega
        simp [hnot]
      rw [h0]
      have hbody : sumN k (fun u => powK rho u.succ.val * timeShiftPlus f (posIdx (k + 1) u.succ)) =
                   rho * sumN k (fun u => powK rho u.val * f (posIdx (k + 1) u.castSucc)) := by
        rw [← sumN_mul_left]
        apply sumN_congr; intro u
        have hgt : k + 1 < (posIdx (k + 1) u.succ).val := by
          simp only [posIdx, Fin.succ]; omega
        simp only [timeShiftPlus, hgt, ↓reduceDIte]
        have hidx : (⟨(posIdx (k + 1) u.succ).val - 1, by omega⟩ : Fin (2 * (k + 1))) =
                    posIdx (k + 1) u.castSucc := by
          apply Fin.ext
          change (k + 1 + (u.val + 1)) - 1 = k + 1 + u.val
          omega
        rw [hidx]
        have hpow : powK rho u.succ.val = powK rho u.val * rho := rfl
        rw [hpow]; grind
      rw [hbody]
      have hlast : sumN (k + 1) (fun u => powK rho u.val * f (posIdx (k + 1) u)) =
                   sumN k (fun u => powK rho u.val * f (posIdx (k + 1) u.castSucc)) := by
        simp only [sumN]
        have hpos_last : posIdx (k + 1) ⟨k, Nat.lt_succ_self k⟩ =
                         ⟨2 * (k + 1) - 1, by omega⟩ := by
          apply Fin.ext; simp only [posIdx]; omega
        rw [hpos_last, hbdry (Nat.zero_lt_succ k)]
        grind
      rw [hlast]; grind
  have hform : osForm (expKernel M rho) (timeShiftPlus f) (timeShiftPlus f) =
               rho * rho * osForm (expKernel M rho) f f := by
    rw [expKernel_osForm_eq M rho (timeShiftPlus_in_halfspace f),
        expKernel_osForm_eq M rho hf, hshift_eq]
    grind
  refine ⟨hform, ?_⟩
  rw [hform]
  have hrp := expKernel_strict_rp M hrho0 f hf
  have hrho2 : rho * rho ≤ 1 := by
    have h1 := mul_le_mul_nonneg_left_K hrho1 hrho0
    grind
  have hle := mul_le_mul_nonneg_right_K hrho2 hrp
  grind

/-- Exact half-space projections `g_+` and `g_-` of an arbitrary observable `g`. -/
def projPlus {M : Nat} (g : Fin (2 * M) → K) : Fin (2 * M) → K :=
  fun x => if M ≤ x.val then g x else 0

def projMinus {M : Nat} (g : Fin (2 * M) → K) : Fin (2 * M) → K :=
  fun x => if x.val < M then g x else 0

theorem projPlus_in_halfspace {M : Nat} (g : Fin (2 * M) → K) : InHalfSpacePlus (projPlus g) := by
  intro x hx
  have hnot : ¬(M ≤ x.val) := by omega
  simp [projPlus, hnot]

theorem projMinus_in_halfspace {M : Nat} (g : Fin (2 * M) → K) : InHalfSpaceMinus (projMinus g) := by
  intro x hx
  have hnot : ¬(x.val < M) := by omega
  simp [projMinus, hnot]

theorem projPlus_add_projMinus {M : Nat} (g : Fin (2 * M) → K) (x : Fin (2 * M)) :
    projPlus g x + projMinus g x = g x := by
  unfold projPlus projMinus
  by_cases h : M ≤ x.val
  · have h' : ¬(x.val < M) := by omega
    simp [h, h']; grind
  · have h' : x.val < M := by omega
    simp [h, h']; grind

/-- Theorem 1.18: Universal Half-Space Splitting Identity & Lower Bound for Arbitrary Flowed Observables.
    For ANY symmetric Theta-invariant RP kernel `W` and ANY `g` (e.g. a time-smeared observable):
      `⟨Theta g, W g⟩ = ⟨Theta g_+, W g_+⟩ + ⟨Theta g_-, W g_-⟩ + 2 ⟨Theta g_-, W g_+⟩`,
    where BOTH diagonal terms are `>= 0`! Thus 100% of any RP violation is isolated in the
    cross-plane interference term `2 ⟨Theta g_-, W g_+⟩`. -/
theorem osForm_halfspace_splitting {M : Nat} {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W)
    (g : Fin (2 * M) → K) :
    osForm W g g =
      osForm W (projPlus g) (projPlus g) +
      osForm W (projMinus g) (projMinus g) +
      2 * osForm W (projMinus g) (projPlus g) := by
  have heq : g = fun x => projPlus g x + projMinus g x := by
    funext x; exact (projPlus_add_projMinus g x).symm
  have hrew : osForm W g g =
      osForm W (fun x => projPlus g x + projMinus g x) (fun x => projPlus g x + projMinus g x) := by
    rw [← heq]
  rw [hrew, osForm_add_left, osForm_add_right, osForm_add_right,
      osForm_symm hsym hinv (projPlus g) (projMinus g)]
  grind

theorem osForm_halfspace_lower_bound {M : Nat} {W : Fin (2 * M) → Fin (2 * M) → K}
    (hsym : IsSymmetricKernel W) (hinv : IsThetaInvariant W) (hrp : IsReflectionPositive W)
    (g : Fin (2 * M) → K) :
    2 * osForm W (projMinus g) (projPlus g) ≤ osForm W g g := by
  rw [osForm_halfspace_splitting hsym hinv g]
  have hp : 0 ≤ osForm W (projPlus g) (projPlus g) := hrp (projPlus g) (projPlus_in_halfspace g)
  have hm : 0 ≤ osForm W (projMinus g) (projMinus g) := by
    rw [← osForm_thetaAct_self hinv (projMinus g)]
    exact hrp (thetaAct (projMinus g)) (thetaAct_maps_minus_to_plus (projMinus_in_halfspace g))
  grind

end ReflectionPositivityCore

/-! ## Section 4: Finite Space-Time Cylinders & Exact RP Preservation under Purely Spatial Smearing -/

section SpatialSmearingPreservation

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Time reflection on a finite space-time cylinder `Fin (2 * M) × Fin S` acts ONLY on time. -/
def cylTheta {M S : Nat} (f : Fin (2 * M) → Fin S → K) : Fin (2 * M) → Fin S → K :=
  fun t s => f (linkReflect M t) s

/-- Positive-time half-space support on the cylinder `Fin (2 * M) × Fin S`. -/
def CylInHalfSpacePlus {M S : Nat} (f : Fin (2 * M) → Fin S → K) : Prop :=
  ∀ t : Fin (2 * M), t.val < M → ∀ s : Fin S, f t s = 0

/-- Cylinder OS reflection bilinear form. -/
def cylOsForm {M S : Nat}
    (W : Fin (2 * M) → Fin S → Fin (2 * M) → Fin S → K)
    (f g : Fin (2 * M) → Fin S → K) : K :=
  sumN (2 * M) (fun t₁ => sumN S (fun s₁ =>
    sumN (2 * M) (fun t₂ => sumN S (fun s₂ =>
      cylTheta f t₁ s₁ * W t₁ s₁ t₂ s₂ * g t₂ s₂))))

/-- Cylinder strict Reflection Positivity on `H_+`. -/
def CylIsReflectionPositive {M S : Nat}
    (W : Fin (2 * M) → Fin S → Fin (2 * M) → Fin S → K) : Prop :=
  ∀ f : Fin (2 * M) → Fin S → K, CylInHalfSpacePlus f → 0 ≤ cylOsForm W f f

/-- Purely spatial smearing operator acting strictly within fixed Euclidean time slices `t = const`. -/
def spatialSmear {M S : Nat} (A : Fin S → Fin S → K)
    (f : Fin (2 * M) → Fin S → K) : Fin (2 * M) → Fin S → K :=
  fun t s => sumN S (fun s' => A s s' * f t s')

/-- Iterated `m`-step purely spatial smearing (e.g. spatial heat-kernel / spatial gradient flow). -/
def spatialSmearIter {M S : Nat} (A : Fin S → Fin S → K) :
    Nat → (Fin (2 * M) → Fin S → K) → (Fin (2 * M) → Fin S → K)
  | 0, f => f
  | m + 1, f => spatialSmear A (spatialSmearIter A m f)

/-- Theorem 1.19: Purely spatial smearing commutes identically with Euclidean time reflection `Theta`. -/
theorem spatialSmear_commutes_theta {M S : Nat} (A : Fin S → Fin S → K)
    (f : Fin (2 * M) → Fin S → K) :
    spatialSmear A (cylTheta f) = cylTheta (spatialSmear A f) := by
  funext t s
  rfl

/-- Theorem 1.20: Purely spatial smearing preserves positive-time half-space support `H_+`. -/
theorem spatialSmear_preserves_halfspace {M S : Nat} (A : Fin S → Fin S → K)
    {f : Fin (2 * M) → Fin S → K} (hf : CylInHalfSpacePlus f) :
    CylInHalfSpacePlus (spatialSmear A f) := by
  intro t ht s
  unfold spatialSmear
  rw [sumN_congr (g := fun _ => (0 : K))]
  · exact sumN_const_zero S
  · intro s'
    rw [hf t ht s']; grind

/-- Theorem 1.21: Exact Preservation of Strict Reflection Positivity under Purely Spatial Smearing.
    For ANY RP kernel `W` on a finite space-time cylinder and ANY purely spatial operator `A`
    (even non-symmetric), `⟨Theta(P_sp f), W (P_sp f)⟩ >= 0` for all `f ∈ H_+`. -/
theorem spatialSmear_preserves_strict_rp {M S : Nat}
    {W : Fin (2 * M) → Fin S → Fin (2 * M) → Fin S → K}
    (hrp : CylIsReflectionPositive W)
    (A : Fin S → Fin S → K)
    {f : Fin (2 * M) → Fin S → K} (hf : CylInHalfSpacePlus f) :
    0 ≤ cylOsForm W (spatialSmear A f) (spatialSmear A f) :=
  hrp (spatialSmear A f) (spatialSmear_preserves_halfspace A hf)

/-- Theorem 1.22: Exact Preservation of Strict RP under Arbitrary `m`-Step Iterated Spatial Flow `P_sp^m`. -/
theorem spatialSmearIter_preserves_strict_rp {M S : Nat}
    {W : Fin (2 * M) → Fin S → Fin (2 * M) → Fin S → K}
    (hrp : CylIsReflectionPositive W)
    (A : Fin S → Fin S → K) (m : Nat)
    {f : Fin (2 * M) → Fin S → K} (hf : CylInHalfSpacePlus f) :
    0 ≤ cylOsForm W (spatialSmearIter A m f) (spatialSmearIter A m f) := by
  have hsupp : CylInHalfSpacePlus (spatialSmearIter A m f) := by
    induction m with
    | zero => exact hf
    | succ k ih => exact spatialSmear_preserves_halfspace A ih
  exact hrp (spatialSmearIter A m f) hsupp

/-- Theorem 1.23: Tensor-Product Space-Time Cylinder RP Construction.
    If temporal kernel `W_T` is RP on `Fin (2*M)` and spatial kernel `W_S` is positive semidefinite
    on `Fin S` (factorized as `W_S(s1,s2) = sum_k mu_k psi_k(s1) psi_k(s2)`, `mu_k >= 0`),
    then the cylinder tensor kernel `W_T ⊗ W_S` is strictly RP on `Fin (2*M) × Fin S`. -/
theorem cylinder_tensor_kernel_rp {M S R : Nat}
    {WT : Fin (2 * M) → Fin (2 * M) → K} (hrpT : IsReflectionPositive WT)
    (WS : Fin S → Fin S → K)
    (mu : Fin R → K) (psi : Fin R → Fin S → K)
    (hmu : ∀ k, 0 ≤ mu k)
    (hfacS : ∀ s₁ s₂, WS s₁ s₂ = sumN R (fun k => mu k * psi k s₁ * psi k s₂)) :
    CylIsReflectionPositive (fun t₁ s₁ t₂ s₂ => WT t₁ t₂ * WS s₁ s₂) := by
  intro f hf
  unfold cylOsForm
  have hrew :
      sumN (2 * M) (fun t₁ => sumN S (fun s₁ =>
        sumN (2 * M) (fun t₂ => sumN S (fun s₂ =>
          cylTheta f t₁ s₁ * (WT t₁ t₂ * WS s₁ s₂) * f t₂ s₂)))) =
      sumN R (fun k => mu k * osForm WT
        (fun t => sumN S (fun s => psi k s * f t s))
        (fun t => sumN S (fun s => psi k s * f t s))) := by
    have hinner : ∀ t₁ s₁ t₂,
        sumN S (fun s₂ => cylTheta f t₁ s₁ * (WT t₁ t₂ * WS s₁ s₂) * f t₂ s₂) =
        sumN R (fun k => mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
          sumN S (fun s₂ => psi k s₂ * f t₂ s₂)) := by
      intro t₁ s₁ t₂
      have h1 : sumN S (fun s₂ => cylTheta f t₁ s₁ * (WT t₁ t₂ * WS s₁ s₂) * f t₂ s₂) =
                sumN S (fun s₂ => sumN R (fun k =>
                  mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ * (psi k s₂ * f t₂ s₂))) := by
        apply sumN_congr; intro s₂
        rw [hfacS s₁ s₂, ← sumN_mul_left, ← sumN_mul_left, ← sumN_mul_right]
        apply sumN_congr; intro k; grind
      rw [h1, sumN_swap]
      apply sumN_congr; intro k
      exact sumN_mul_left _ _
    have hmid : ∀ t₁,
        sumN S (fun s₁ => sumN (2 * M) (fun t₂ =>
          sumN S (fun s₂ => cylTheta f t₁ s₁ * (WT t₁ t₂ * WS s₁ s₂) * f t₂ s₂))) =
        sumN R (fun k => sumN (2 * M) (fun t₂ =>
          mu k * (sumN S (fun s₁ => psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
            sumN S (fun s₂ => psi k s₂ * f t₂ s₂)))) := by
      intro t₁
      have h1 : sumN S (fun s₁ => sumN (2 * M) (fun t₂ =>
          sumN S (fun s₂ => cylTheta f t₁ s₁ * (WT t₁ t₂ * WS s₁ s₂) * f t₂ s₂))) =
          sumN S (fun s₁ => sumN (2 * M) (fun t₂ =>
            sumN R (fun k => mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
              sumN S (fun s₂ => psi k s₂ * f t₂ s₂)))) := by
        apply sumN_congr; intro s₁; apply sumN_congr; intro t₂; exact hinner t₁ s₁ t₂
      rw [h1]
      have h2 : sumN S (fun s₁ => sumN (2 * M) (fun t₂ =>
          sumN R (fun k => mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
            sumN S (fun s₂ => psi k s₂ * f t₂ s₂)))) =
          sumN (2 * M) (fun t₂ => sumN S (fun s₁ =>
            sumN R (fun k => mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
              sumN S (fun s₂ => psi k s₂ * f t₂ s₂)))) := sumN_swap _
      rw [h2]
      have h3 : sumN (2 * M) (fun t₂ => sumN S (fun s₁ =>
          sumN R (fun k => mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
            sumN S (fun s₂ => psi k s₂ * f t₂ s₂)))) =
          sumN (2 * M) (fun t₂ => sumN R (fun k => sumN S (fun s₁ =>
            mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
              sumN S (fun s₂ => psi k s₂ * f t₂ s₂)))) := by
        apply sumN_congr; intro t₂; exact sumN_swap _
      rw [h3, sumN_swap]
      apply sumN_congr; intro k
      apply sumN_congr; intro t₂
      have hpull : sumN S (fun s₁ => mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
          sumN S (fun s₂ => psi k s₂ * f t₂ s₂)) =
          mu k * (sumN S (fun s₁ => psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
            sumN S (fun s₂ => psi k s₂ * f t₂ s₂)) := by
        have hstep : sumN S (fun s₁ => mu k * (psi k s₁ * cylTheta f t₁ s₁) * WT t₁ t₂ *
            sumN S (fun s₂ => psi k s₂ * f t₂ s₂)) =
            sumN S (fun s₁ => (psi k s₁ * cylTheta f t₁ s₁) *
              (mu k * WT t₁ t₂ * sumN S (fun s₂ => psi k s₂ * f t₂ s₂))) := by
          apply sumN_congr; intro s₁; grind
        rw [hstep, sumN_mul_right]; grind
      exact hpull
    have houter := sumN_congr hmid
    rw [houter, sumN_swap]
    apply sumN_congr; intro k
    unfold osForm
    rw [← sumN_mul_left]
    apply sumN_congr; intro t₁
    rw [← sumN_mul_left]
    apply sumN_congr; intro t₂
    simp only [thetaAct, cylTheta]
  rw [hrew]
  apply sumN_nonneg; intro k
  have hfk : InHalfSpacePlus (fun t => sumN S (fun s => psi k s * f t s)) := by
    intro t ht
    dsimp only
    rw [sumN_congr (g := fun _ => (0 : K))]
    · exact sumN_const_zero S
    · intro s; rw [hf t ht s]; grind
  exact mul_nonneg_K (hmu k) (hrpT _ hfk)

end SpatialSmearingPreservation

end AlmostRPFlow
