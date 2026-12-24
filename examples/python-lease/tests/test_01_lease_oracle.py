# BEGIN GENERATED PARITY HARNESS
import json
import os
from pathlib import Path
import socket
import sys
import unittest

PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT))
if (PROJECT_ROOT / "src").is_dir():
    sys.path.insert(0, str(PROJECT_ROOT / "src"))

SLUG = "01-lease"
SCHEMA = "sha256:b6c2e3c340e6b1df51add0d57692f7166528f4e7406ee77a070e99d1e9b6c261"


def not_connected():
    """Stands in for your code until Adapter calls it."""
    raise NotImplementedError("Adapter does not call your code yet")
# END GENERATED PARITY HARNESS

from lease import Lease


class Adapter:
    """Calls the production code. Each sequence of commands gets a new Adapter."""

    def __init__(self, setup):
        self.lease = Lease(setup["ttl"])

    def acquire(self, args):
        return {"granted": self.lease.acquire(args["client"], args["now"])}

    def release(self, args):
        return {"released": self.lease.release(args["client"])}

    def observe(self):
        return {"held": self.lease.held}


# BEGIN GENERATED PARITY TESTS
def as_json(value):
    return json.dumps(value, allow_nan=False)


def run_sequence(value, place):
    """Run one sequence of commands on a new adapter. `place` names the step that runs."""
    adapter = Adapter(value["setup"])
    steps = []
    for index, command in enumerate(value["commands"]):
        name, args = command["name"], command["args"]
        place[0] = f"command {index + 1} ({name})"
        if name == "acquire":
            result = adapter.acquire(args)
        elif name == "release":
            result = adapter.release(args)
        else:
            raise AssertionError("the feature has no such command")
        # As text at once, because a later command can change the objects.
        result = as_json(result)
        steps.append(f'{{"result": {result}, "state": {as_json(adapter.observe())}}}')
    return '{"steps": [' + ", ".join(steps) + "]}"


def answer(message):
    place = ["start"]
    try:
        output = run_sequence(message["input"], place)
        return f'{{"type": "result", "id": {as_json(message["id"])}, "output": {output}}}'
    except (Exception, SystemExit) as error:  # Code that raises has given a wrong answer.
        text = f"{place[0]}: {type(error).__name__}: {error}"
        return json.dumps({"type": "panic", "id": message["id"], "message": text})


class ModelParity(unittest.TestCase):
    """Runs the sequences that `bluffproof verify` sends, and returns what Adapter answers."""

    def test_agrees_with_the_model(self):
        address = os.environ.get("BLUFFPROOF_ADAPTER_SOCKET")
        if not address:
            self.skipTest("run bluffproof verify --require-suites to compare Adapter with the model")
        connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        connection.connect(address)
        with connection, connection.makefile("rwb") as stream:

            def send(line):
                stream.write(line.encode() + b"\n")
                stream.flush()

            send(json.dumps({"type": "hello", "protocols": [1],
                             "token": os.environ.get("BLUFFPROOF_ADAPTER_TOKEN"), "adapter": "python",
                             "spec": SLUG, "schema": SCHEMA}))
            for line in stream:
                message = json.loads(line)
                kind = message["type"]
                if kind == "case":
                    send(answer(message))
                elif kind == "done":
                    self.assertTrue(message["passed"], message["message"])
                    return
                elif kind == "skip":
                    self.skipTest(message["message"])
                elif kind != "welcome":
                    self.fail(f"bluffproof verify refused this test: {message['message']}")
        self.fail("bluffproof verify closed the connection")
# END GENERATED PARITY TESTS
