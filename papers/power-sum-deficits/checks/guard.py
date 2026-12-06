"""Memory/time watchdog: import guard; guard.start(max_gb=2.0, max_min=15) at the top of a heavy script.
Exits the process with code 3 when resident memory or wall time exceeds the limit (hard rule of the hardening brief)."""
import os, threading, time
try:
    import psutil
except ImportError:
    psutil = None

def start(max_gb=2.0, max_min=15):
    t0 = time.time()
    def run():
        proc = psutil.Process(os.getpid()) if psutil else None
        while True:
            time.sleep(1.0)
            if proc is not None and proc.memory_info().rss > max_gb * 2**30:
                print("GUARD: memory limit exceeded, exiting", flush=True); os._exit(3)
            if time.time() - t0 > max_min * 60:
                print("GUARD: time limit exceeded, exiting", flush=True); os._exit(4)
    th = threading.Thread(target=run, daemon=True); th.start()
